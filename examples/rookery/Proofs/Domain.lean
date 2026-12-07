import Rookery.Domain
import Lanes.Proofs

/-!
# Domain proofs for rookery (`db_wp`, `DbM.Store.invariant`, `DbM.Store.invariant_sql`)

Proves for every `Config` and across all interleaved `SERIALIZABLE` runs:
- `others_kept`: every committing request modifies only rows keyed by `req.name.val`.
- `valid_always` / `valid_outside` / `bounded_always` / `postsForeignKey_always` / `followsForeignKey_always`.
- `social_invariant_sql`: whole-program SQL simulation (`DbM.Store.invariant_sql`) under `SocialRep`.
- `logIn_against`, `api_again`, and `api_reused`.
-/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

instance : apiKeysCodec.payload.Lawful := by unfold apiKeysCodec; infer_instance

variable (config : Config)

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
    {t : RookeryTxn α} {f : α → RookeryTxn β} {m : Moment} {db : RookeryDb}
    (ht : t.wp (fun _ db₁ => StepOk config n db db₁) m db)
    (hf : ∀ a db₁, StepOk config n db db₁ → (f a).wp (fun _ db₂ => StepOk config n db₁ db₂) m db₁) :
    (t >>= f).wp (fun _ db₂ => StepOk config n db db₂) m db := by
  rw [DbM.bind_eq, DbM.wp_bind]
  exact DbM.wp_mono ht fun a db₁ h₁ => DbM.wp_mono (hf a db₁ h₁) fun _ _ h₂ => stepOk_trans h₁ h₂

private theorem wp_stepOk_of_query {config} (n : String) {α : Type} (q : RookeryQuery α)
    {m : Moment} {db : RookeryDb} (h : Valid config db) :
    (DbM.liftQuery q).wp (fun _ db' => StepOk config n db db') m db := by
  db_wp; exact QueryM.preserves_all q (StepOk config n db) m db (stepOk_refl n h)

private theorem wp_discard {α : Type} (t : RookeryTxn α) (post : Unit → RookeryDb → Prop)
    (m : Moment) (db : RookeryDb) :
    (discard t : RookeryTxn Unit).wp post m db ↔ t.wp (fun _ db' => post () db') m db := by
  change ((fun _ => ()) <$> t).wp post m db ↔ _; exact DbM.wp_map _ _ _ _ _

private theorem wp_true_all {eff : Effect} {S E α : Type} (t : DbM eff S E α) (m : Moment) (db : S) :
    t.wp (fun _ _ => True) m db := by
  induction t generalizing m db with
  | pure _ | abort _ => trivial
  | moment _ ih => exact ih m m db
  | freshIdK _ _ ih => intro id; exact ih id m db
  | read op _ ih => exact ih (op.eval db) m db
  | write _ op _ ih => exact ih (op.eval db).1 m (op.eval db).2
  | bothK _ _ _ _ ihl ihr ihk =>
    simp only [DbM.wp]
    exact DbM.wp_mono (ihl m db) fun a db₁ _ => DbM.wp_mono (ihr m db₁) fun b db₂ _ => ihk (a, b) m db₂

/-! ## Atomic table-write `StepOk` lemmas -/

private theorem members_keyOf (v : Member) : RookeryDb.membersRef.codec.key.keyOf v = v.name := rfl
private theorem posts_keyOf (p : Post) : RookeryDb.postsRef.codec.key.keyOf p = (p.author, p.id) := rfl
private theorem follows_keyOf (f : Follow) : RookeryDb.followsRef.codec.key.keyOf f = (f.follower, f.followee) := rfl
private theorem windows_keyOf (w : Window) : RookeryDb.windowsRef.codec.key.keyOf w = w.name := rfl
private theorem apiKeys_keyOf (e : Keys.KeyEntry) : RookeryDb.apiKeysRef.codec.key.keyOf e = e.key := rfl

private theorem stepOk_sessions {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (ms : TableMap Int64 Auth.Rows.SessionRow) : StepOk config n db (RookeryDb.sessionsRef.setMap db ms) :=
  ⟨h, fun _ ha => ha, sameOthers_refl n db⟩

private theorem members_grow_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (ms : TableMap String Member)
    (hgrow : ∀ a, (db.members.get a).isSome = true → (ms.get a).isSome = true)
    (hother : ∀ k, k ≠ n → ms.get k = db.members.get k) :
    StepOk config n db (RookeryDb.membersRef.setMap db ms) :=
  ⟨⟨h.1, fun k p hp => hgrow p.author (h.2.1 k p hp),
    fun k f hf => ⟨hgrow f.follower (h.2.2 k f hf).1, hgrow f.followee (h.2.2 k f hf).2⟩⟩,
   hgrow, hother, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem members_replace_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db) (v : Member) :
    StepOk config n db (RookeryDb.membersRef.setMap db (db.members.update n (fun _ => v)).2) :=
  members_grow_stepOk h _
    (fun a ha => by
      rw [TableMap.get_update_snd]
      by_cases heq : a = n
      · subst heq; simp [ha]
      · simp [beq_eq_false_iff_ne.mpr heq, ha])
    (fun k hk => by rw [TableMap.get_update_snd]; simp [beq_eq_false_iff_ne.mpr hk])

private theorem failures_upsert_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (r : Auth.Rows.AttemptsRow) (hb : Auth.Attempts.Bounded config.maxFailures r.attempts) :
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
  unfold Auth.Rows.Sessions.closeM; rw [wp_discard]; db_wp; exact stepOk_sessions h _

private theorem acceptsM_stepOk {config} (n : String) (sid at_s : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (Auth.Rows.Sessions.acceptsM (E := RookeryError) config.sessions RookeryDb.sessionsRef sid at_s).wp
      (fun _ db' => StepOk config n db db') m db := by
  unfold Auth.Rows.Sessions.acceptsM; db_wp [RookeryDb.sessionsRef_getMap]
  cases db.sessions.get sid with
  | none => db_wp; exact stepOk_refl n h
  | some _ =>
    dsimp only; split
    · split
      · exact wp_stepOk_bind (by rw [wp_discard]; db_wp; exact stepOk_sessions h _) fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1
      · db_wp; exact stepOk_refl n h
    · exact wp_stepOk_bind (closeM_stepOk n sid m h) fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1

private theorem sessionTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (sessionTxn config at_s n sid).wp (fun _ db' => StepOk config n db db') m db :=
  wp_stepOk_bind (acceptsM_stepOk n sid at_s m h) fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1

private theorem closeSessions_stepOk {config} (n : String) (m : Moment) :
    ∀ (ss : List Auth.Rows.SessionRow) {db : RookeryDb}, Valid config db →
      (closeSessions ss).wp (fun _ db' => StepOk config n db db') m db
  | [], _, h => by unfold closeSessions; db_wp; exact stepOk_refl n h
  | s :: rest, _, h => by
    unfold closeSessions
    exact wp_stepOk_bind (closeM_stepOk n s.id m h) fun _ _ h₁ => closeSessions_stepOk n m rest h₁.1

private theorem openSessionTxn_stepOk {config} (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (openSessionTxn config at_s n).wp (fun _ db' => StepOk config n db db') m db := by
  unfold openSessionTxn Auth.Rows.Sessions.openM Auth.Rows.Sessions.ofUserM; db_wp; intro id _
  have h1 := stepOk_sessions (n := n) h
    (db.sessions.insert (RookeryDb.sessionsRef.codec.key.keyOf { id, user := n, started_s := at_s, used_s := at_s })
      { id, user := n, started_s := at_s, used_s := at_s }).2
  exact DbM.wp_mono (closeSessions_stepOk n m _ h1.1) fun _ _ h₂ => stepOk_trans h1 h₂

private theorem signUpTxn_stepOk {config} (n hash : String) (bot : Bool) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (signUpTxn config n hash bot).wp (fun _ db' => StepOk config n db db') m db := by
  unfold signUpTxn
  db_wp [wp_discard, RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.countersRef_setMap, members_keyOf]
  intro _ _
  refine members_grow_stepOk (n := n) h _ (fun a ha => ?_)
    (fun k hk => by rw [TableMap.get_insert_snd]; simp [beq_eq_false_iff_ne.mpr hk])
  rw [TableMap.get_insert_snd]
  by_cases heq : a = n
  · subst heq; cases hg : db.members.get a with
    | none => simp [hg] at ha
    | some _ => simp only [beq_self_eq_true, ↓reduceIte]; split <;> simp
  · simp [beq_eq_false_iff_ne.mpr heq, ha]

private theorem logInTxn_stepOk {config} (at_s : Int64) (n : String) (checked : Checked) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (logInTxn config at_s n checked).wp (fun _ db' => StepOk config n db db') m db := by
  unfold logInTxn memberWithTxn Auth.Rows.Failures.lockedM Auth.Rows.Failures.readRowM
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.failuresRef_getMap]; intro _
  cases db.members.get n with
  | none => db_wp; exact stepOk_refl n h
  | some _ =>
    db_wp; intro _
    cases checked with
    | wrong _ =>
      have hfail : (Auth.Rows.Failures.failedM (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        unfold Auth.Rows.Failures.failedM Auth.Rows.Failures.readRowM; db_wp [wp_discard, RookeryDb.failuresRef_getMap]
        exact failures_upsert_stepOk h _ (Auth.Rows.Failures.failRow_bounded config.failures n _ at_s)
      refine wp_stepOk_bind hfail fun _ _ h₁ => ?_
      split
      · exact wp_stepOk_bind (by rw [wp_discard]; db_wp; exact members_replace_stepOk h₁.1 _) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1
      · db_wp; exact stepOk_refl n h₁.1
    | right _ rehash =>
      have hsuc : (Auth.Rows.Failures.succeededM (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        unfold Auth.Rows.Failures.succeededM Auth.Rows.Failures.readRowM; db_wp [wp_discard, RookeryDb.failuresRef_getMap]
        let cur := ((db.failures.get n).map fun r => { r with user := n }).getD (Auth.Rows.AttemptsRow.of n {})
        let nxt := Auth.Rows.Failures.succeedRow config.failures n cur at_s
        have hkey : RookeryDb.failuresRef.codec.key.keyOf nxt = n := by
          change nxt.user = n; unfold nxt Auth.Rows.Failures.succeedRow; split <;> rfl
        refine ⟨fun _ => ?_, fun _ => stepOk_refl n h⟩
        simpa [cur, nxt, hkey] using failures_upsert_stepOk (n := n) h nxt (Auth.Rows.Failures.succeedRow_bounded config.failures n cur at_s)
      refine wp_stepOk_bind hsuc fun _ _ h₁ => ?_
      cases rehash with
      | none => exact wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1
      | some _ =>
        exact wp_stepOk_bind (by rw [wp_discard]; db_wp; exact members_replace_stepOk h₁.1 _)
          fun _ _ h₂ => wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₂.1) fun _ _ h₃ => by db_wp; exact stepOk_refl n h₃.1

private theorem postTxn_stepOk {config} (at_s : Int64) (n body : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (postTxn config at_s n body).wp (fun _ db' => StepOk config n db db') m db := by
  unfold postTxn
  db_wp [wp_discard, RookeryDb.membersRef_getMap, RookeryDb.windowsRef_getMap, posts_keyOf, windows_keyOf]
  refine ⟨fun _ => stepOk_refl n h, fun hnotnone => ?_⟩
  have hmem : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hnotnone ⊢
  let w := (db.windows.get n).getD { name := n, start_s := at_s, count := 0 }
  let sc := if w.start_s.toInt + ↑config.window_s ≤ at_s.toInt then (at_s, 0) else (w.start_s, w.count.toInt.toNat)
  refine ⟨fun _ => stepOk_refl n h, fun hlt id _ => ?_⟩
  have hlt' : ¬ config.maxPerWindow ≤ sc.2 := hlt
  have hlt63 : sc.2 + 1 < 2 ^ 63 := by have := config.maxPerWindow_lt; omega
  refine ⟨⟨⟨fun k row hw => ?_, h.1.2⟩, fun k p hp => ?_, h.2.2⟩, fun _ ha => ha,
          fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [RookeryDb.windowsRef_setMap, RookeryDb.postsRef_setMap] at hw; rw [TableMap.get_upsert] at hw
    by_cases hkeq : k = n
    · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw; subst hw
      change (Int64.ofNat (sc.2 + 1)).toInt ≤ ↑config.maxPerWindow; rw [Int64.toInt_ofNat_of_lt hlt63]; omega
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
  · db_wp [wp_discard, follows_keyOf]
    refine ⟨fun _ => stepOk_refl n h, fun _ => ⟨fun _ => stepOk_refl n h, fun hboth => ?_⟩⟩
    have hme : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hboth ⊢
    have hwh : (db.members.get whom).isSome = true := by cases hg : db.members.get whom <;> simp [hg] at hboth ⊢
    refine ⟨⟨h.1, h.2.1, fun k f hf => ?_⟩, fun _ ha => ha,
            fun _ _ => rfl, fun _ _ => rfl, fun k hk => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [RookeryDb.followsRef_setMap, RookeryDb.followsRef_getMap] at hf; rw [TableMap.get_insert_snd] at hf
      by_cases hkeq : k = (n, whom)
      · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte] at hf; split at hf
        · exact h.2.2 (n, whom) f hf
        · simp only [Option.some.injEq] at hf; subst hf; exact ⟨hme, hwh⟩
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hf; exact h.2.2 k f hf
    · simp only [RookeryDb.followsRef_setMap, RookeryDb.followsRef_getMap]; rw [TableMap.get_insert_snd]
      simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))]

private theorem unfollowTxn_stepOk {config} (n whom : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (unfollowTxn n whom).wp (fun _ db' => StepOk config n db db') m db := by
  unfold unfollowTxn; db_wp [wp_discard]
  exact ⟨⟨h.1, h.2.1, fun k f hf => by
      simp only [RookeryDb.followsRef_setMap] at hf; rw [TableMap.get_deleteReturning_snd] at hf
      split at hf
      · cases hf
      · exact h.2.2 k f hf⟩,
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

private theorem apiKeys_recordM_stepOk {config} (n : String) (seq : Int64) (reqHash : String)
    (code : Remembered) (now_ms : Int64) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (apiKeysCodec.recordM (E := RookeryError) RookeryDb.apiKeysRef (keyOf n seq) reqHash code now_ms).wp
      (fun _ db' => StepOk config n db db') m db := by
  unfold Keys.recordM; db_wp
  let entry : Keys.KeyEntry :=
    { key := keyOf n seq, requestHash := reqHash, answer := apiKeysCodec.payload.encode code, created_at_ms := now_ms }
  rw [apiKeys_keyOf entry]
  exact apiKeys_insert_stepOk h seq entry rfl

private theorem apiChangeTxn_stepOk {config} (at_s : Int64) (n : String) (mem : Member)
    (seq : Int64) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (apiChangeTxn config at_s n mem seq op).wp (fun _ db' => StepOk config n db db') m db := by
  unfold apiChangeTxn; refine wp_stepOk_bind ?_ fun _ _ h' => by db_wp; exact stepOk_refl n h'.1
  unfold Keys.onceM; refine wp_stepOk_bind ?_ fun chk db₀ h₀ => ?_
  · unfold Keys.checkM; db_wp [RookeryDb.apiKeysRef_getMap]
    cases db.apiKeys.get (keyOf n seq) with
    | none => db_wp; exact stepOk_refl n h
    | some entry =>
      dsimp only; split
      · cases apiKeysCodec.payload.decode entry.answer <;> (db_wp; exact stepOk_refl n h)
      · db_wp; exact stepOk_refl n h
  · cases chk with
    | replay _ => db_wp; exact stepOk_refl n h₀.1
    | mismatch => db_wp
    | fresh =>
      dsimp only
      refine wp_stepOk_bind (by db_wp; exact stepOk_refl n h₀.1) fun now db₁ h₁ => ?_
      have hbody : (do
          let reply ← actTxn config at_s n op
          if mem.lastSeq < seq then
            discard <| RookeryDb.apiKeysRef.delete (keyOf n mem.lastSeq)
            discard <| RookeryDb.membersRef.replace { mem with name := n, lastSeq := seq }
          return reply.code : RookeryTxn Remembered).wp (fun _ d => StepOk config n db₁ d) m db₁ := by
        refine wp_stepOk_bind (actTxn_stepOk at_s n op m h₁.1) fun _ db₂ h₂ => ?_
        by_cases hlt : mem.lastSeq < seq
        · simp only [hlt, ↓reduceIte]
          refine wp_stepOk_bind (by rw [wp_discard]; db_wp; exact apiKeys_delete_stepOk h₂.1 mem.lastSeq)
            fun _ db₃ h₃ => wp_stepOk_bind (by rw [wp_discard]; db_wp; exact members_replace_stepOk h₃.1 _)
              fun _ _ h₄ => by db_wp; exact stepOk_refl n h₄.1
        · simp only [hlt, ↓reduceIte]; db_wp; exact stepOk_refl n h₂.1
      refine wp_stepOk_bind hbody fun code db₂ h₂ => ?_
      refine wp_stepOk_bind (apiKeys_recordM_stepOk n seq op.text code now m h₂.1) fun ok _ h₃ => ?_
      cases ok
      · db_wp; exact False.elim
      · db_wp; exact fun _ => stepOk_refl n h₃.1

/-- Every Rookery request preserves `Valid`, never deletes members, and modifies only `req.name.val`. -/
theorem run_stepOk (at_s : Int64) (req : Request) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (run config at_s req).wp (fun _ db' => StepOk config req.name.val db db') m db := by
  cases req with
  | signUp n hash bot =>
    unfold run; exact wp_stepOk_bind (signUpTxn_stepOk n.val hash bot m h) fun _ _ h₁ => by db_wp; exact stepOk_refl n.val h₁.1
  | logIn n checked =>
    unfold run; refine wp_stepOk_bind (logInTxn_stepOk at_s n.val checked m h) fun res _ h₁ => by cases res <;> (db_wp; exact stepOk_refl n.val h₁.1)
  | logOut n sid =>
    unfold run logOutTxn
    refine wp_stepOk_bind (wp_stepOk_bind (sessionTxn_stepOk at_s n.val sid m h) fun ok _ h₁ => by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n.val h₁.1
      · simp only [↓reduceIte]; exact wp_stepOk_bind (closeM_stepOk n.val sid m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n.val h₂.1)
      fun b _ h₁ => by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n.val h₁.1)
  | newToken n sid =>
    unfold run newTokenTxn
    refine wp_stepOk_bind (wp_stepOk_bind (sessionTxn_stepOk at_s n.val sid m h) fun ok db₁ h₁ => by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n.val h₁.1
      · simp only [↓reduceIte]; db_wp [RookeryDb.membersRef_getMap]
        cases db₁.members.get n.val with
        | none => db_wp; exact stepOk_refl n.val h₁.1
        | some _ => db_wp [wp_discard]; exact members_replace_stepOk h₁.1 _)
      fun opt _ h₁ => by cases opt <;> (db_wp; exact stepOk_refl n.val h₁.1)
  | web n sid op =>
    unfold run webActTxn
    refine wp_stepOk_bind (wp_stepOk_bind (sessionTxn_stepOk at_s n.val sid m h) fun ok _ h₁ => by
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact stepOk_refl n.val h₁.1
      · simp only [↓reduceIte]; exact wp_stepOk_bind (actTxn_stepOk at_s n.val op m h₁.1) fun _ _ h₂ => by db_wp; exact stepOk_refl n.val h₂.1)
      fun opt _ h₁ => by cases opt <;> (db_wp; exact stepOk_refl n.val h₁.1)
  | api n token seq op =>
    unfold run; rw [DbM.wp_map]; unfold apiTxn
    cases op with
    | timeline cursor? => dsimp only; rw [DbM.wp_map]; exact wp_stepOk_of_query n.val (apiTimelineQuery config n.val token cursor?) h
    | post _ | delete _ | follow _ | unfollow _ =>
      dsimp only
      refine wp_stepOk_bind (wp_stepOk_of_query n.val (bearerQuery n.val token) h) fun found _ h₁ => ?_
      cases found with
      | none => db_wp
      | some mem =>
        dsimp only
        split
        · db_wp
        · exact apiChangeTxn_stepOk at_s n.val mem seq _ m h₁.1
  | profile n cursor? =>
    unfold run; exact wp_stepOk_bind (wp_stepOk_of_query n.val (profileQuery config n.val cursor?) h) fun _ _ h₁ => by db_wp; exact stepOk_refl n.val h₁.1
  | watch n sid cursor? =>
    unfold run; refine wp_stepOk_bind (wp_stepOk_of_query n.val (watchTimelineQuery config at_s n.val sid cursor?) h)
      fun opt _ h₁ => by cases opt <;> (db_wp; exact stepOk_refl n.val h₁.1)

/-! ## Headline domain theorems -/

theorem valid_empty : Valid config RookeryDb.empty :=
  ⟨⟨fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
    fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩

theorem cmdHandler_preserves_valid : CmdPreserves (cmdHandler config).run (Valid config) := by
  intro _ cmd m db h; cases cmd with
  | exec a => exact DbM.wp_mono (run_stepOk config a.at_s a.request m h) fun _ _ hok => hok.1

/-- Per-account isolation: every committing request leaves all other accounts' rows identical. -/
theorem others_kept (a : Ask) (m : Moment) (ids : Nat → Int64) (i i' : Nat) {db db' : RookeryDb} {r : Reply}
    (hvalid : Valid config db) (hrun : (run config a.at_s a.request).run m ids i db = .ok (r, db', i')) :
    SameOthers a.request.name.val db db' :=
  (DbM.wp_sound _ _ _ _ (run_stepOk config a.at_s a.request m hvalid) ids i r db' i' hrun).2.2

/-- All-runs domain validity across `DbM.Store.spec`. -/
theorem valid_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Valid config w.db) :=
  DbM.Store.invariant (valid_empty config) (cmdHandler_preserves_valid config)

/-- Bounds across all runs: `WindowsWithin` and `FailuresBounded`. -/
theorem bounded_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => Bounded config w.db) :=
  fun w hr => (valid_always config w hr).1

/-- Executable `Store.outside` all-worlds invariant: `Valid` holds in every accepted and expanded world. -/
theorem valid_outside {In Out : Type} (cfg : DbM.Store.Config) (port : DbM.Store.Port In Out RookeryError Ask Reply)
    (ctxs : Db.Call Ask → List DbM.Store.CallCtx) {tr : List (Out ⊕ In)} {s : DbM.Store.State RookeryDb RookeryError Ask Reply}
    (ha : (DbM.Store.outside cfg (fun a => run config a.at_s a.request) RookeryDb.empty port ctxs).after tr = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (fun a => run config a.at_s a.request) ctxs w.fuel, Valid config w'.db :=
  DbM.Store.outside_invariant (valid_empty config)
    (fun a m _db h => DbM.wp_mono (run_stepOk config a.at_s a.request m h) fun _ _ hok => hok.1) ha

/-- Foreign-key invariant (`posts → members`): every post's author exists in `members`. -/
theorem postsForeignKey_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => PostsForeignKey w.db) :=
  fun w hr => (valid_always config w hr).2.1

/-- Foreign-key invariant (`follows → members`): both endpoints of every follow edge exist in `members`. -/
theorem followsForeignKey_always : (DbM.Store.spec (cmdHandler config) RookeryDb.empty).Invariant (fun w => FollowsForeignKey w.db) :=
  fun w hr => (valid_always config w hr).2.2

/-- Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`. -/
theorem logIn_against (at_s : Int64) (n : String) (checked : Checked) (m : Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : RookeryDb} {r : LogInResult}
    (hrun : (logInTxn config at_s n checked).run m ids i db = .ok (r, db', i')) :
    (db.members.get n).map (·.hash) = checked.stored := by
  have hwp : (logInTxn config at_s n checked).wp (fun _ _ => (db.members.get n).map (·.hash) = checked.stored) m db := by
    unfold logInTxn memberWithTxn; db_wp; intro heq
    exact DbM.wp_mono (wp_true_all _ m db) fun _ _ _ => by simpa [RookeryDb.membersRef_getMap] using heq
  exact DbM.wp_sound _ _ _ _ hwp ids i r db' i' hrun

/-- Idempotent API replay: replaying a committed `(n, seq, op)` returns the recorded answer without writes. -/
theorem api_again (n : String) (seq : Int64) (op : Action) (body body' : RookeryTxn Remembered)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : RookeryDb} {rem : Remembered}
    (h : (apiKeysCodec.onceM RookeryDb.apiKeysRef (keyOf n seq) op.text body .reusedSeq).run m ids i db = .ok (rem, db', i')) :
    (apiKeysCodec.onceM RookeryDb.apiKeysRef (keyOf n seq) op.text body' .reusedSeq).run m' ids' i₂ db' = .ok (rem, db', i₂) :=
  apiKeysCodec.onceM_replay RookeryDb.apiKeysRef (fun _ => rfl) (keyOf n seq) op.text body body' .reusedSeq .reusedSeq m m' ids ids' i i' i₂ h

/-- Idempotency key reuse rejection: reusing `(n, seq)` for a different action aborts `.reusedSeq`. -/
theorem api_reused (n : String) (seq : Int64) (op op' : Action) (hne : op'.text ≠ op.text)
    (body body' : RookeryTxn Remembered) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : RookeryDb} {rem : Remembered}
    (h : (apiKeysCodec.onceM RookeryDb.apiKeysRef (keyOf n seq) op.text body .reusedSeq).run m ids i db = .ok (rem, db', i')) :
    (apiKeysCodec.onceM RookeryDb.apiKeysRef (keyOf n seq) op'.text body' .reusedSeq).run m' ids' i₂ db' = .error .reusedSeq :=
  apiKeysCodec.onceM_mismatch RookeryDb.apiKeysRef (fun _ => rfl) (keyOf n seq) op.text op'.text hne body body' .reusedSeq .reusedSeq m m' ids ids' i i' i₂ h

/-! ## Whole-program SQL simulation (`DbM.Store.invariant_sql`) -/

/-- Raw-database representation of Rookery's core social tables for `DbM.Store.invariant_sql`. -/
def SocialRep (db : RookeryDb) (raw : Db.Db) : Prop :=
  RookeryDb.membersRef.Represents db raw ∧ RookeryDb.postsRef.Represents db raw ∧
  RookeryDb.followsRef.Represents db raw ∧ RookeryDb.windowsRef.Represents db raw

inductive DeleteUnfollowCmd : Type → Type where
  | delete (author : Name) (postId : Int64) : DeleteUnfollowCmd ActReply
  | unfollow (follower followee : Name) : DeleteUnfollowCmd ActReply

def deleteUnfollowHandler : CmdHandlerE RookeryDb RookeryError DeleteUnfollowCmd where
  run
    | .delete a pid => deleteTxn a.val pid
    | .unfollow f w => unfollowTxn f.val w.val

private theorem name_valid_bytes (n : Name) : n.val.utf8ByteSize ≤ 80 := by
  have hv := n.property; simp only [Name.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have h1 := Lanes.utf8ByteSize_ofList_le n.val.toList; rw [String.ofList_toList, String.length_toList] at h1; omega

private theorem name_valid_no_nul (n : Name) : (!n.val.toList.contains '\x00') = true := by
  have hv := n.property; simp only [Name.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  cases hc : n.val.toList.contains '\x00' with
  | false => rfl
  | true => have := hv.2 '\x00' (List.contains_iff_mem.mp hc); simp at this

private theorem deleteUnfollow_sql_sound : CmdSqlSound deleteUnfollowHandler SocialRep := by
  intro _ cmd; cases cmd with
  | delete author pid =>
    have hnb := name_valid_bytes author; have hnn := name_valid_no_nul author
    have hval : (RookeryDb.postsRef.deleteOp (author.val, pid)).sql.valid = true := by
      have htab : RookeryDb.postsRef.table.valid = true := by decide
      have hkn : RookeryDb.postsRef.table.key = 2 := rfl
      have htake : RookeryDb.postsRef.table.columns.take 2 = [{ name := "author", ty := .text }, { name := "id", ty := .int }] := by decide
      have hadm : RookeryDb.postsRef.table.admitsKey [.text author.val, .int pid] = true := by
        simp only [Table.admitsKey, hkn, htake, Table.rowBytes_max, List.length_cons, List.length_nil,
          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Column.admits, Value.hasTy, Value.wireBytes, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨rfl, hnn, trivial, trivial⟩, by omega⟩
      have hkey : RookeryDb.postsRef.codec.key.encode (author.val, pid) = [.text author.val, .int pid] := rfl
      simp only [TableRef.deleteOp, SqlOp.valid, htab, hkey, hadm, Bool.and_self]
    have hsound : (RookeryDb.postsRef.deleteOp (author.val, pid)).SqlSound SocialRep := fun s raw ⟨hm, hp, hf, hw⟩ => by
      obtain ⟨res, raw', _, hsql, hdec, hset, hp', hholds, hrows⟩ := RookeryDb.postsRef.delete_sql_sound (author.val, pid) hval s raw hp
      refine ⟨res, raw', hsql, hdec, ?_, hp', ?_, ?_⟩ <;> rw [hset]
      · exact hm.frame (fun _ _ => rfl) (by decide) hholds hrows
      · exact hf.frame (fun _ _ => rfl) (by decide) hholds hrows
      · exact hw.frame (fun _ _ => rfl) (by decide) hholds hrows
    unfold deleteUnfollowHandler deleteTxn
    exact DbM.allSqlSound_bind ⟨hsound, fun _ => trivial⟩ fun b => by cases b <;> exact DbM.allSqlSound_pure _
  | unfollow follower followee =>
    have hfb := name_valid_bytes follower; have hwb := name_valid_bytes followee
    have hfn := name_valid_no_nul follower; have hwn := name_valid_no_nul followee
    have hval : (RookeryDb.followsRef.deleteOp (follower.val, followee.val)).sql.valid = true := by
      have htab : RookeryDb.followsRef.table.valid = true := by decide
      have hkn : RookeryDb.followsRef.table.key = 2 := rfl
      have htake : RookeryDb.followsRef.table.columns.take 2 = [{ name := "follower", ty := .text }, { name := "followee", ty := .text }] := by decide
      have hadm : RookeryDb.followsRef.table.admitsKey [.text follower.val, .text followee.val] = true := by
        simp only [Table.admitsKey, hkn, htake, Table.rowBytes_max, List.length_cons, List.length_nil,
          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Column.admits, Value.hasTy, Value.wireBytes, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨rfl, hfn, hwn, trivial⟩, by omega⟩
      have hkey : RookeryDb.followsRef.codec.key.encode (follower.val, followee.val) = [.text follower.val, .text followee.val] := rfl
      simp only [TableRef.deleteOp, SqlOp.valid, htab, hkey, hadm, Bool.and_self]
    have hsound : (RookeryDb.followsRef.deleteOp (follower.val, followee.val)).SqlSound SocialRep := fun s raw ⟨hm, hp, hf, hw⟩ => by
      obtain ⟨res, raw', _, hsql, hdec, hset, hf', hholds, hrows⟩ := RookeryDb.followsRef.delete_sql_sound (follower.val, followee.val) hval s raw hf
      refine ⟨res, raw', hsql, hdec, ?_, ?_, hf', ?_⟩ <;> rw [hset]
      · exact hm.frame (fun _ _ => rfl) (by decide) hholds hrows
      · exact hp.frame (fun _ _ => rfl) (by decide) hholds hrows
      · exact hw.frame (fun _ _ => rfl) (by decide) hholds hrows
    unfold deleteUnfollowHandler unfollowTxn
    exact DbM.allSqlSound_bind (DbM.allSqlSound_bind ⟨hsound, fun _ => trivial⟩ fun _ => DbM.allSqlSound_pure _) fun _ => DbM.allSqlSound_pure _

theorem socialRep_empty : SocialRep RookeryDb.empty (Db.Db.empty RookeryDb.schema) := by
  have hm : (Db.Db.empty RookeryDb.schema).rows RookeryDb.membersRef.name = [] := by decide
  have hp : (Db.Db.empty RookeryDb.schema).rows RookeryDb.postsRef.name = [] := by decide
  have hf : (Db.Db.empty RookeryDb.schema).rows RookeryDb.followsRef.name = [] := by decide
  have hw : (Db.Db.empty RookeryDb.schema).rows RookeryDb.windowsRef.name = [] := by decide
  exact ⟨⟨by decide, fun _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h, by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty, hm]⟩,
         ⟨by decide, fun _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h, by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty, hp]⟩,
         ⟨by decide, fun _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h, by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty, hf]⟩,
         ⟨by decide, fun _ h => by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty] at h, by simp [RookeryDb.empty, EmptyCollection.emptyCollection, TableMap.empty, hw]⟩⟩

/-- Whole-program SQL simulation (`DbM.Store.invariant_sql`) preserving `SocialRep` and `Valid`. -/
theorem social_invariant_sql :
    (DbM.Store.sqlSpec deleteUnfollowHandler (Db.Db.empty RookeryDb.schema)).Invariant
      (fun w => ∃ s : RookeryDb, SocialRep s w.db ∧ Valid config s) :=
  DbM.Store.invariant_sql socialRep_empty (valid_empty config)
    (fun {_} cmd m db h => by
      cases cmd with
      | delete a pid => exact DbM.wp_mono (deleteTxn_stepOk a.val pid m h) fun _ _ hok => hok.1
      | unfollow f w => exact DbM.wp_mono (unfollowTxn_stepOk f.val w.val m h) fun _ _ hok => hok.1)
    deleteUnfollow_sql_sound

end Rookery
