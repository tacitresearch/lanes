import Rookery.Domain
import Lanes.Proofs

/-! # Rookery's commands: each changes only its account's rows and keeps `Valid`, in every run of the store and as SQL, and commits what it is asked under stated preconditions; one that draws an id commits or aborts `.idCollision` on any database -/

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

/-! ## Atomic table-write `StepOk` lemmas -/

private theorem members_keyOf (v : Member) : RookeryDb.membersRef.codec.keyOf v = v.name := rfl
private theorem posts_keyOf (p : Post) : RookeryDb.postsRef.codec.keyOf p = (p.author, p.id) := rfl
private theorem follows_keyOf (f : Follow) : RookeryDb.followsRef.codec.keyOf f = (f.follower, f.followee) := rfl
private theorem windows_keyOf (w : Window) : RookeryDb.windowsRef.codec.keyOf w = w.name := rfl
private theorem sessions_keyOf (s : Auth.Rows.SessionRow) : RookeryDb.sessionsRef.codec.keyOf s = s.id := rfl

private theorem members_grow_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (ms : TableMap String Member)
    (hgrow : ∀ a, (db.members.get a).isSome = true → (ms.get a).isSome = true)
    (hother : ∀ k, k ≠ n → ms.get k = db.members.get k)
    (hkeyed : ∀ k m, ms.get k = some m → m.name = k) :
    StepOk config n db (RookeryDb.membersRef.setMap db ms) :=
  ⟨⟨h.1, fun k p hp => hgrow p.author (h.2.1 k p hp),
    fun k f hf => ⟨hgrow f.follower (h.2.2.1 k f hf).1, hgrow f.followee (h.2.2.1 k f hf).2⟩,
    hkeyed, h.2.2.2.2⟩,
   hgrow, { members := hother }⟩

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
        exact h.2.2.2.1 k m hm)

private theorem failures_upsert_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (r : Auth.Rows.AttemptsRow) (hb : Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) :
    StepOk config n db (RookeryDb.failuresRef.setMap db (db.failures.upsert n r)) := by
  refine ⟨⟨⟨h.1.1, fun u row hget => ?_⟩, h.2.1, h.2.2⟩, fun _ ha => ha, { failures := ?_ }⟩
  · simp only [RookeryDb.failuresRef_setMap] at hget; rw [TableMap.get_upsert] at hget
    by_cases heq : u = n
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; subst hget; exact hb
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget; exact h.1.2 u row hget
  · intro k hk; simp only [RookeryDb.failuresRef_setMap]; rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hk]

private theorem apiKeys_delete_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db) (seq : Int64) :
    StepOk config n db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.deleteReturning (keyOf n seq)).2) :=
  ⟨h, fun _ ha => ha,
   { apiKeys := fun k hk => by
       simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_deleteReturning_snd]
       simp [beq_eq_false_iff_ne.mpr (hk seq)] }⟩

private theorem apiKeys_insert_stepOk {config} {n : String} {db : RookeryDb} (h : Valid config db)
    (seq : Int64) (e : IdempotencyKeys.Entry) (he : e.key = keyOf n seq) :
    StepOk config n db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.insert e.key e).2) :=
  ⟨h, fun _ ha => ha,
   { apiKeys := fun k hk => by
       simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_insert_snd, he]
       simp [beq_eq_false_iff_ne.mpr (hk seq)] }⟩

/-! ## Session, auth, and social transaction preservation via `db_wp` -/

private theorem close_stepOk {config} (n : String) (sid : Int64) (m : Moment) {db : RookeryDb}
    (h : Valid config db) (hown : ∀ r, db.sessions.get sid = some r → r.user = n) :
    (Auth.Rows.Sessions.close (E := RookeryError) RookeryDb.sessionsRef sid).wp
      (fun _ db' => StepOk config n db db') m db := by
  rw [Auth.Rows.Sessions.wp_close]
  refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => h.2.2.2.2 k s (TableMap.get_deleteReturning_mem hs)⟩,
    fun _ ha => ha,
    { sessionsFwd := fun k r hget hne => ?_
      sessionsBwd := fun _ _ hget _ => TableMap.get_deleteReturning_mem hget }⟩
  simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_deleteReturning_snd]
  have hkne : k ≠ sid := fun heq => hne (hown r (heq ▸ hget))
  simp [beq_eq_false_iff_ne.mpr hkne, hget]

private theorem accepts_stepOk {config} (n : String) (sid at_s : Int64) (m : Moment) {db : RookeryDb}
    (h : Valid config db) (hown : ∀ r, db.sessions.get sid = some r → r.user = n) :
    (Auth.Rows.Sessions.accepts (E := RookeryError) config.sessions RookeryDb.sessionsRef sid at_s).wp
      (fun _ db₁ => StepOk config n db db₁ ∧ ∀ r, db₁.sessions.get sid = some r → r.user = n) m db := by
  refine Auth.Rows.Sessions.wp_accepts config.sessions RookeryDb.sessionsRef sid at_s _ m db
    (fun _ => ⟨stepOk_refl n h, hown⟩)
    (fun r hget _ => ⟨⟨stepOk_refl n h, hown⟩, fun _ => ?_⟩)
    (fun _ _ _ => ?_)
  · have hget' : db.sessions.get sid = some r := hget
    have hrid : r.id = sid := h.2.2.2.2 sid r hget'
    have hid : RookeryDb.sessionsRef.codec.keyOf { r with used_s := max at_s r.used_s } = sid := hrid
    have hrn : r.user = n := hown r hget'
    rw [hid]
    refine ⟨⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => ?_⟩, fun _ ha => ha,
      { sessionsFwd := fun k s hs hne => ?_
        sessionsBwd := fun k s' hs' hne => ?_ }⟩, fun s' hs' => ?_⟩
    · simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_update_snd] at hs
      by_cases hk : k = sid
      · subst hk; simp [hget'] at hs; exact hs ▸ hrid
      · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at hs
        exact h.2.2.2.2 k s hs
    · simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_update_snd]
      have hk : k ≠ sid := fun heq => hne (hown s (heq ▸ hs))
      simp [beq_eq_false_iff_ne.mpr hk, hs]
    · simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_update_snd] at hs'
      by_cases hk : k = sid
      · subst hk; simp [hget'] at hs'; exact absurd (hs' ▸ hrn) hne
      · simpa [beq_eq_false_iff_ne.mpr hk] using hs'
    · simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_update_snd,
        beq_self_eq_true, ↓reduceIte, hget', Option.map_some, Option.some.injEq] at hs'
      exact hs' ▸ hrn
  · have hclose : StepOk config n db
        (RookeryDb.sessionsRef.setMap db ((RookeryDb.sessionsRef.getMap db).deleteReturning sid).2) := by
      have := close_stepOk n sid m h hown
      rwa [Auth.Rows.Sessions.wp_close] at this
    refine ⟨hclose, fun s' hs' => ?_⟩
    simp [RookeryDb.sessionsRef_setMap, TableMap.get_deleteReturning_snd] at hs'

private theorem sessionTxn_owner_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (sessionTxn config at_s n sid).wp
      (fun ok db₁ => StepOk config n db db₁ ∧ (ok = true → ∀ r, db₁.sessions.get sid = some r → r.user = n))
      m db := by
  unfold sessionTxn
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, RookeryDb.sessionsRef_getMap]
  cases hg : db.sessions.get sid with
  | none => exact ⟨stepOk_refl n h, fun hok => by cases hok⟩
  | some r =>
    dsimp only
    by_cases hrn : r.user = n
    · simp only [hrn, ↓reduceIte]
      have hown : ∀ s, db.sessions.get sid = some s → s.user = n := fun s hs => by
        rw [hg, Option.some.injEq] at hs; exact hs ▸ hrn
      rw [DbM.bind_eq, DbM.wp_bind]
      exact DbM.wp_mono (accepts_stepOk n sid at_s m h hown) fun _ _ ⟨h₁, hown₁⟩ =>
        ⟨h₁, fun _ => hown₁⟩
    · simp only [hrn, ↓reduceIte]
      exact ⟨stepOk_refl n h, fun hok => by cases hok⟩

private theorem sessionTxn_stepOk {config} (at_s : Int64) (n : String) (sid : Int64) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (sessionTxn config at_s n sid).wp (fun _ db' => StepOk config n db db') m db :=
  DbM.wp_mono (sessionTxn_owner_stepOk at_s n sid m h) fun _ _ h₁ => h₁.1

private theorem mem_of_mem_take {α : Type} : ∀ {k : Nat} {xs : List α} {a : α}, a ∈ xs.take k → a ∈ xs
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | _ + 1, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_take hrest)

private theorem mem_scanInOrder {K V : Type} [BEq K] [LawfulBEq K] {m : TableMap K V}
    {p : V → Bool} {cmp : V → V → Bool} {limit : Nat} {s : V}
    (h : s ∈ m.scanInOrder p cmp limit) : (∃ k, m.get k = some s) ∧ p s = true := by
  have hm : s ∈ m.filter p := List.mem_mergeSort.mp (mem_of_mem_take h)
  simp only [TableMap.filter, List.mem_map, List.mem_filter, Prod.exists] at hm
  obtain ⟨k, v, ⟨hkv, hp⟩, rfl⟩ := hm
  exact ⟨⟨k, (TableMap.get_some_iff_mem m k v).mpr hkv⟩, hp⟩

private theorem openSessionTxn_stepOk {config} (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (openSessionTxn config at_s n).wp (fun _ db' => StepOk config n db db') m db := by
  unfold openSessionTxn
  db_wp [Auth.Rows.Sessions.wp_create, Auth.Rows.Sessions.ofUser,
    RookeryDb.sessionsRef_getMap, sessions_keyOf]
  intro id _
  let row : Auth.Rows.SessionRow := { id, user := n, started_s := at_s, used_s := at_s }
  let db₁ := RookeryDb.sessionsRef.setMap db (db.sessions.insert id row).2
  have h1 : StepOk config n db db₁ := by
    refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => ?_⟩, fun _ ha => ha,
      { sessionsFwd := fun sid r hget hne => ?_
        sessionsBwd := fun sid r' hget' hne => ?_ }⟩
    · rcases TableMap.get_insert_mem hs with ⟨rfl, rfl⟩ | hold
      · rfl
      · exact h.2.2.2.2 k s hold
    · simp only [db₁, RookeryDb.sessionsRef_setMap, TableMap.get_insert_snd]
      split
      · exact hget
      · next hnot =>
        have hne_id : sid ≠ id := fun heq => hnot (heq ▸ (TableMap.contains_iff_exists_get _ _).mpr ⟨r, hget⟩)
        simp [beq_eq_false_iff_ne.mpr hne_id, hget]
    · rcases TableMap.get_insert_mem hget' with ⟨_, rfl⟩ | hold
      · exact absurd rfl hne
      · exact hold
  let I (d : RookeryDb) : Prop :=
    StepOk config n db d ∧ ∀ k r, d.sessions.get k = some r → db₁.sessions.get k = some r
  refine DbM.wp_mono (DbM.wp_forM _ _ I m db₁ ⟨h1, fun _ _ hg => hg⟩ fun s hs db' ⟨hstep, hsub⟩ => ?_)
    fun _ _ hI => hI.1
  obtain ⟨⟨k, hget₁⟩, huser⟩ := mem_scanInOrder (List.mem_mergeSort.mp (mem_of_mem_take hs))
  have hsid : s.id = k := h1.1.2.2.2.2 k s hget₁
  have hget_sid : db₁.sessions.get s.id = some s := hsid ▸ hget₁
  have hsn : s.user = n := beq_iff_eq.mp huser
  have hown : ∀ r, db'.sessions.get s.id = some r → r.user = n := fun r hr => by
    have := hsub s.id r hr
    rw [hget_sid, Option.some.injEq] at this
    exact this ▸ hsn
  rw [Auth.Rows.Sessions.wp_close]
  have hclose : StepOk config n db' (RookeryDb.sessionsRef.setMap db' ((RookeryDb.sessionsRef.getMap db').deleteReturning s.id).2) := by
    have := close_stepOk n s.id m hstep.1 hown
    rwa [Auth.Rows.Sessions.wp_close] at this
  exact ⟨stepOk_trans hstep hclose, fun k' r' hr' => hsub k' r' (TableMap.get_deleteReturning_mem hr')⟩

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
      · exact h.2.2.2.1 k row hrow
      · simp only [Option.some.injEq] at hrow; subst hrow; rfl
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte, ite_self] at hrow
      exact h.2.2.2.1 k row hrow

private theorem logInTxn_stepOk {config} (at_s : Int64) (n : String) (checked : Checked) (m : Moment)
    {db : RookeryDb} (h : Valid config db) :
    (logInTxn config at_s n checked).wp (fun _ db' => StepOk config n db db') m db := by
  unfold logInTxn memberWithTxn
  db_wp [Auth.Rows.Failures.wp_locked, RookeryDb.membersRef_getMap, RookeryDb.failuresRef_getMap]; intro _
  cases hg : db.members.get n with
  | none => db_wp; exact stepOk_refl n h
  | some mem =>
    have hname : mem.name = n := h.2.2.2.1 n mem hg
    db_wp; intro _
    cases checked with
    | wrong _ =>
      have hfail : (Auth.Rows.Failures.failed (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        db_wp [Auth.Rows.Failures.wp_failed, RookeryDb.failuresRef_getMap]
        exact failures_upsert_stepOk h _ (Auth.Rows.Failures.failRow_bounded config.failures n _ at_s)
      exact wp_stepOk_bind hfail fun _ _ h₁ => by db_wp; exact stepOk_refl n h₁.1
    | right _ rehash =>
      have hsuc : (Auth.Rows.Failures.succeeded (E := RookeryError) config.failures RookeryDb.failuresRef n at_s).wp
          (fun _ d => StepOk config n db d) m db := by
        db_wp [Auth.Rows.Failures.wp_succeeded, RookeryDb.failuresRef_getMap]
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
          { posts := fun k hk => ?_, windows := fun k hk => ?_ }⟩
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
     fun _ ha => ha,
     { posts := fun k hk => by
         simp only [RookeryDb.postsRef_setMap]; rw [TableMap.get_deleteReturning_snd]
         simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, postId) from fun heq => hk (congrArg Prod.fst heq))] }⟩
  exact ⟨fun _ => hdel, fun _ => hdel⟩

private theorem followTxn_stepOk {config} (n whom : String) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (followTxn n whom).wp (fun _ db' => StepOk config n db db') m db := by
  unfold followTxn; split
  · db_wp; exact stepOk_refl n h
  · db_wp [follows_keyOf]
    refine ⟨fun _ => stepOk_refl n h, fun _ => ⟨fun _ => stepOk_refl n h, fun hboth =>
      ⟨fun _ => stepOk_refl n h, fun _ => ?_⟩⟩⟩
    have hme : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hboth ⊢
    have hwh : (db.members.get whom).isSome = true := by cases hg : db.members.get whom <;> simp [hg] at hboth ⊢
    refine ⟨⟨h.1, h.2.1, fun k f hf => ?_, h.2.2.2⟩, fun _ ha => ha, { follows := fun k hk => ?_ }⟩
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
    fun _ ha => ha,
    { follows := fun k hk => by
        simp only [RookeryDb.followsRef_setMap]; rw [TableMap.get_deleteReturning_snd]
        simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))] }⟩

private theorem actTxn_stepOk {config} (at_s : Int64) (n : String) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (actTxn config at_s n op).wp (fun _ db' => StepOk config n db db') m db := by
  cases op with
  | post body => exact postTxn_stepOk at_s n body.val m h
  | delete pid => exact deleteTxn_stepOk n pid m h
  | follow whom => exact followTxn_stepOk n whom.val m h
  | unfollow whom => exact unfollowTxn_stepOk n whom.val m h

private theorem apiChangeTxn_stepOk {config} (at_s : Int64) (n : String) (mem : Member) (hname : mem.name = n)
    (seq : Int64) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid config db) :
    (apiChangeTxn config at_s n mem seq op).wp (fun _ db' => StepOk config n db db') m db := by
  unfold apiChangeTxn
  refine apiKeysCodec.wp_once (keyOf n seq) op.text _ _ _ m db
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
  rw [DbM.bind_eq, DbM.wp_bind]
  refine DbM.wp_mono (sessionTxn_owner_stepOk at_s n sid m h) fun ok db₁ ⟨h₁, hown⟩ => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact h₁
  · simp only [↓reduceIte]
    exact DbM.wp_mono (wp_stepOk_bind (close_stepOk n sid m h₁.1 (hown rfl)) fun _ _ h₂ => by
      db_wp; exact stepOk_refl n h₂.1) fun _ _ h₂ => stepOk_trans h₁ h₂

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
      db_wp; exact members_replace_stepOk h₁.1 { mem with token := mem.token + 1 } (h₁.1.2.2.2.1 n mem hg)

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
  unfold apiTxn bearerQuery
  db_wp [RookeryDb.membersRef_getMap]
  cases hg : db.members.get n with
  | none => trivial
  | some mem =>
    have hname : mem.name = n := h.2.2.2.1 n mem hg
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

/-! ## What each command commits

`DbM.wpTotal`: under the hypotheses the command commits, for every clock and every drawn id, with
the result and rows stated. The last conjunct of each says which tables changed at all. -/

/-- **A sign-up for a free name commits.** With the name unused and room for another account, it
stores the member row it was given, with no token and no API change yet, and nothing else. -/
theorem signUp_commits (n hash : String) (bot : Bool) (m : Moment) {db : RookeryDb}
    (hfree : db.members.get n = none)
    (hroom : db.members.size < config.maxAccounts) :
    (signUpTxn config n hash bot).wpTotal (fun _ db' =>
      db'.members.get n = some { name := n, hash, bot, token := 0, lastSeq := 0 } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      { db' with members := db.members } = db) m db := by
  unfold signUpTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, members_keyOf]
  simp only [TableMap.size] at hroom
  simp +contextual [hfree, TableMap.contains, TableMap.countWhere]
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hroom

/-- An open session of `n`'s is accepted, and at most its time of last use is written. -/
private theorem sessionTxn_open (at_s : Int64) (n : String) (sid : Int64) (m : Moment) {db : RookeryDb}
    {r : Auth.Rows.SessionRow} (hget : db.sessions.get sid = some r) (hid : r.id = sid) (huser : r.user = n)
    (hlive : Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true) :
    (sessionTxn config at_s n sid).wpTotal (fun ok db₁ => ok = true ∧ (db₁ = db ∨ db₁ =
      { db with sessions := (db.sessions.update sid fun _ => { r with used_s := max at_s r.used_s }).2 }))
      m db := by
  unfold sessionTxn Auth.Rows.Sessions.accepts Auth.Rows.Sessions.close
  db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap, sessions_keyOf, hget, huser]
  subst hid huser; simp [hlive]

/-- Session `sid` is `n`'s and open at `at_s`: stored under its own id, neither idle nor too old. -/
def SessionOpen (at_s : Int64) (n : String) (sid : Int64) (db : RookeryDb) : Prop :=
  ∃ r, db.sessions.get sid = some r ∧ r.id = sid ∧ r.user = n ∧
    Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true

/-- **Logging out of an open session commits and closes it:** its row is gone, and every other
session and table is as it was. -/
theorem logOut_commits (at_s : Int64) (n : String) (sid : Int64) (m : Moment) {db : RookeryDb}
    (hopen : SessionOpen config at_s n sid db) :
    (logOutTxn config at_s n sid).wpTotal (fun ok db' =>
      ok = true ∧ db'.sessions.get sid = none ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with sessions := db.sessions } = db) m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold logOutTxn
  rw [DbM.bind_eq, DbM.wpTotal_bind]
  refine DbM.wpTotal_mono (sessionTxn_open config at_s n sid m hget hid huser hlive) fun ok db₁ ⟨hok, hdb⟩ => ?_
  subst hok
  unfold Auth.Rows.Sessions.close
  db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap]
  rcases hdb with rfl | rfl <;> simp +contextual

/-- **A new API token for a member with an open session commits:** the token returned is the
stored one plus one, the member's row holds it, and only that row and the session's time of last
use change. -/
theorem newToken_commits (at_s : Int64) (n : String) (sid : Int64) (m : Moment) {db : RookeryDb}
    {mem : Member} (hopen : SessionOpen config at_s n sid db)
    (hmem : db.members.get n = some mem) (hname : mem.name = n) :
    (newTokenTxn config at_s n sid).wpTotal (fun token db' =>
      token = some (mem.token + 1) ∧
      db'.members.get n = some { mem with token := mem.token + 1 } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with members := db.members, sessions := db.sessions } = db) m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold newTokenTxn
  rw [DbM.bind_eq, DbM.wpTotal_bind]
  refine DbM.wpTotal_mono (sessionTxn_open config at_s n sid m hget hid huser hlive) fun ok db₁ ⟨hok, hdb⟩ => ?_
  subst hok
  have hmem₁ : db₁.members.get n = some mem := by rcases hdb with rfl | rfl <;> exact hmem
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, members_keyOf, hmem₁, hname]
  rcases hdb with rfl | rfl <;> simp +contextual [hmem]

/-- With no session stored and room for one, opening a session stores exactly its row. A drawn id
that a stored session holds aborts `.idCollision`, so with sessions stored `wpTotal`, which is for
every id, does not hold. -/
private theorem openSessionTxn_first (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb}
    (hfirst : db.sessions.size = 0) (hmax : 0 < config.maxSessions) :
    (openSessionTxn config at_s n).wpTotal (fun sid db' => db' = { db with sessions :=
      (TableMap.empty.upsert sid { id := sid, user := n, started_s := at_s, used_s := at_s }) }) m db := by
  have hempty : db.sessions = TableMap.empty := TableMap.ext (List.eq_nil_of_length_eq_zero hfirst)
  unfold openSessionTxn Auth.Rows.Sessions.create Auth.Rows.Sessions.ofUser Auth.Rows.Sessions.close
  db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap, sessions_keyOf, hempty]
  intro id
  have hins : ∀ row : Auth.Rows.SessionRow, (TableMap.empty : TableMap Int64 Auth.Rows.SessionRow).insert id row =
      (true, TableMap.empty.upsert id row) := fun _ => rfl
  have hent : ∀ row : Auth.Rows.SessionRow,
      ((TableMap.empty : TableMap Int64 Auth.Rows.SessionRow).upsert id row).entries = [(id, row)] := fun _ => rfl
  simp only [hins, TableMap.scanInOrder, TableMap.filter, hent, List.length_take, List.length_mergeSort,
    List.length_map, Bool.not_true, Bool.false_eq_true, false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
  generalize hl : List.filter _ [(id, _)] = l
  have hlen : l.length ≤ 1 := hl ▸ List.length_filter_le _ _
  rw [show min (config.maxSessions + 1) l.length - config.maxSessions = 0 by omega]
  rfl

/-- **A right password at an unlocked account logs in.** For a member whose stored hash is the one
checked, not locked out at `at_s`, on a database holding no session (`openSessionTxn_first`), the
log-in commits `.loggedIn` with a session stored for `n` from `at_s`, the member's hash replaced
by `rehash` if there is one, and only `n`'s member and failure rows and that session written. -/
theorem logIn_commits (at_s : Int64) (n : String) (rehash : Option String) (m : Moment) {db : RookeryDb}
    {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (hunlocked : ∀ r, db.failures.get n = some r → Auth.Rows.Failures.isLocked config.failures r at_s = false)
    (hfirst : db.sessions.size = 0) (hmax : 0 < config.maxSessions) :
    (logInTxn config at_s n (.right mem.hash rehash)).wpTotal (fun res db' =>
      ∃ sid, res = .loggedIn sid at_s ∧
        db'.sessions.get sid = some { id := sid, user := n, started_s := at_s, used_s := at_s } ∧
        db'.members.get n = some { mem with hash := rehash.getD mem.hash } ∧
        (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
        (∀ k, k ≠ n → db'.failures.get k = db.failures.get k) ∧
        { db' with members := db.members, failures := db.failures, sessions := db.sessions } = db) m db := by
  subst hname
  have hnot : Auth.Rows.Failures.isLocked config.failures (((db.failures.get mem.name).map fun r =>
      { r with user := mem.name }).getD (Auth.Rows.AttemptsRow.of mem.name {})) at_s = false := by
    cases hg : db.failures.get mem.name with
    | none => rfl
    | some r => exact hunlocked r hg
  have hkey : ∀ cur, RookeryDb.failuresRef.codec.keyOf
      (Auth.Rows.Failures.succeedRow config.failures mem.name cur at_s) = mem.name := fun cur => by
    change (Auth.Rows.Failures.succeedRow config.failures mem.name cur at_s).user = mem.name
    unfold Auth.Rows.Failures.succeedRow; split <;> rfl
  unfold logInTxn memberWithTxn Auth.Rows.Failures.locked Auth.Rows.Failures.succeeded
    Auth.Rows.Failures.readRow
  cases rehash <;>
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.failuresRef_getMap,
    RookeryDb.failuresRef_setMap, members_keyOf, hmem, hnot, hkey, Checked.stored]
  all_goals
    simp only [Option.map_some, false_imp_iff, not_false_eq_true, true_imp_iff, true_and, and_true,
      not_true_eq_false]
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    refine DbM.wpTotal_mono (openSessionTxn_first config at_s _ m hfirst hmax) fun sid db' hdb => ?_ <;>
    subst hdb <;> simp +contextual [hmem]

/-- A member under the follow limit who follows another member not yet followed stores that edge. -/
private theorem followTxn_new (n whom : String) (m : Moment) {db : RookeryDb} (hne : whom ≠ n)
    (hme : (db.members.get n).isSome = true) (hwhom : (db.members.get whom).isSome = true)
    (hnew : db.follows.get (n, whom) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (followTxn n whom).wpTotal (E := RookeryError) (fun reply db' => reply = .followed ∧ db' =
      { db with follows := db.follows.upsert (n, whom) { follower := n, followee := whom } }) m db := by
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp hme
  obtain ⟨target, hwhom⟩ := Option.isSome_iff_exists.mp hwhom
  unfold followTxn DbM.both4
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.followsRef_getMap, RookeryDb.followsRef_setMap, follows_keyOf,
    hne, hme, hwhom, hnew]
  simp only [TableMap.countWhere] at hfew
  simp only [not_false_eq_true, true_imp_iff, false_imp_iff, true_and]
  refine (TableRef.wpTotal_scanWhere _ _ _ _ _ _ _).mpr ?_
  simp [RookeryDb.followsRef_getMap, hnew, TableMap.insert, TableMap.contains, TableMap.scanInOrder,
    TableMap.filter]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfew

/-- A member's first post, with no rate-limit window yet, stores the post and a window of one. A
drawn id that one of `n`'s posts holds aborts `.idCollision`, so with posts of `n`'s stored
`wpTotal`, which is for every id, does not hold. -/
private theorem postTxn_first (at_s : Int64) (n body : String) (m : Moment) {db : RookeryDb}
    (hme : (db.members.get n).isSome = true) (hposts : ∀ id, db.posts.get (n, id) = none)
    (hwindow : db.windows.get n = none) (hrate : 0 < config.maxPerWindow) :
    (postTxn config at_s n body).wpTotal (fun reply db' => ∃ id, reply = .posted id ∧ db' =
      { db with posts := db.posts.upsert (n, id) { author := n, id, body, posted_s := at_s },
                windows := db.windows.upsert n { name := n, start_s := at_s, count := 1 } }) m db := by
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp hme
  unfold postTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.windowsRef_getMap, RookeryDb.windowsRef_setMap,
    RookeryDb.postsRef_getMap, RookeryDb.postsRef_setMap, posts_keyOf, windows_keyOf, hme, hposts, hwindow]
  simp [hposts, TableMap.insert, TableMap.contains, hrate]

/-- With an open session of `n`'s, `webActTxn` commits what `actTxn` commits, on a database whose
sessions differ from `db`'s at most at `sid`. -/
private theorem webActTxn_open (at_s : Int64) (n : String) (sid : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (post : Option ActReply → RookeryDb → Prop)
    (hact : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid → s.get k = db.sessions.get k) →
      (actTxn config at_s n op).wpTotal (fun a db' => post (some a) db') m { db with sessions := s }) :
    (webActTxn config at_s n sid op).wpTotal post m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold webActTxn
  rw [DbM.bind_eq, DbM.wpTotal_bind]
  refine DbM.wpTotal_mono (sessionTxn_open config at_s n sid m hget hid huser hlive) fun ok db₁ ⟨hok, hdb⟩ => ?_
  subst hok
  simp only [↓reduceIte]
  db_wp
  rcases hdb with rfl | rfl
  · exact hact _ fun _ _ => rfl
  · exact hact _ fun k hk => by simp [hk]

/-- **A signed-in member's first post is stored under their account** (`postTxn_first`): the
action commits `.posted id`, with the post under `(n, id)` and a rate-limit window of one; only
those two rows and the session's time of last use change. -/
theorem webAct_post_commits (at_s : Int64) (n : String) (sid : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (hme : (db.members.get n).isSome = true)
    (hposts : ∀ id, db.posts.get (n, id) = none) (hwindow : db.windows.get n = none)
    (hrate : 0 < config.maxPerWindow) :
    (webActTxn config at_s n sid (.post body)).wpTotal (fun reply db' => ∃ id,
      reply = some (.posted id) ∧
      db'.posts.get (n, id) = some { author := n, id, body := body.val, posted_s := at_s } ∧
      (∀ k, k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
      db'.windows.get n = some { name := n, start_s := at_s, count := 1 } ∧
      (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with posts := db.posts, windows := db.windows, sessions := db.sessions } = db) m db := by
  refine webActTxn_open config at_s n sid _ m hopen _ fun s hs => ?_
  refine DbM.wpTotal_mono (postTxn_first config at_s n body.val m (db := { db with sessions := s })
    hme hposts hwindow hrate) fun a db' ⟨id, ha, hdb⟩ => ⟨id, ?_⟩
  subst ha hdb
  simp +contextual [hs]

/-- **A signed-in member's follow is stored:** following another member, not yet followed and
under the follow limit, commits `.followed` with the edge `(n, whom)`; only it and the session's
time of last use change. -/
theorem webAct_follow_commits (at_s : Int64) (n : String) (sid : Int64) (whom : Name) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (hne : whom.val ≠ n)
    (hme : (db.members.get n).isSome = true) (hwhom : (db.members.get whom.val).isSome = true)
    (hnew : db.follows.get (n, whom.val) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (webActTxn config at_s n sid (.follow whom)).wpTotal (fun reply db' =>
      reply = some .followed ∧
      db'.follows.get (n, whom.val) = some { follower := n, followee := whom.val } ∧
      (∀ k, k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with follows := db.follows, sessions := db.sessions } = db) m db := by
  refine webActTxn_open config at_s n sid _ m hopen _ fun s hs => ?_
  refine DbM.wpTotal_mono (followTxn_new n whom.val m (db := { db with sessions := s })
    hne hme hwhom hnew hfew) fun a db' ⟨ha, hdb⟩ => ?_
  subst ha hdb
  simp +contextual [hs]

/-- **A signed-in member's delete removes their post:** it commits `.deleted`, and only that post
and the session's time of last use change. -/
theorem webAct_delete_commits (at_s : Int64) (n : String) (sid postId : Int64) (m : Moment)
    {db : RookeryDb} {p : Post} (hopen : SessionOpen config at_s n sid db)
    (hpost : db.posts.get (n, postId) = some p) :
    (webActTxn config at_s n sid (.delete postId)).wpTotal (fun reply db' =>
      reply = some .deleted ∧
      db'.posts.get (n, postId) = none ∧
      (∀ k, k ≠ (n, postId) → db'.posts.get k = db.posts.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with posts := db.posts, sessions := db.sessions } = db) m db := by
  refine webActTxn_open config at_s n sid _ m hopen _ fun s hs => ?_
  unfold actTxn deleteTxn
  db_wp [RookeryDb.postsRef_getMap, RookeryDb.postsRef_setMap]
  simp +contextual [hs, hpost, TableMap.contains]

/-- **A signed-in member's unfollow removes the edge:** it commits `.unfollowed`, and only the edge
`(n, whom)` and the session's time of last use change. -/
theorem webAct_unfollow_commits (at_s : Int64) (n : String) (sid : Int64) (whom : Name) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) :
    (webActTxn config at_s n sid (.unfollow whom)).wpTotal (fun reply db' =>
      reply = some .unfollowed ∧
      db'.follows.get (n, whom.val) = none ∧
      (∀ k, k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with follows := db.follows, sessions := db.sessions } = db) m db := by
  refine webActTxn_open config at_s n sid _ m hopen _ fun s hs => ?_
  unfold actTxn unfollowTxn
  db_wp [RookeryDb.followsRef_getMap, RookeryDb.followsRef_setMap]
  simp +contextual [hs]

/-- With `n`'s token and a `seq` above the last one, not yet recorded, `apiTxn` commits what
`actTxn` commits, then moves `lastSeq` to `seq`, drops the last change's key, and records the reply
under `keyOf n seq`. -/
private theorem apiTxn_fresh (at_s : Int64) (n : String) (seq : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ActReply → RookeryDb → Prop)
    (hact : (actTxn config at_s n op).wpTotal (fun a db₁ => db₁.apiKeys = db.apiKeys ∧ post a { db₁ with
      members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
      apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
        { key := keyOf n seq, requestHash := op.text, answer := apiKeysCodec.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms } }) m db) :
    (apiTxn config at_s n mem.token seq op).wpTotal post m db := by
  subst hname
  have hfilter : Option.filter (fun m : Member => decide (m.token ≠ 0 ∧ mem.token = m.token)) (some mem) =
      some mem := by simp [Option.filter, htoken]
  have hnot : ¬seq < mem.lastSeq := Int64.lt_asymm hseq
  unfold apiTxn bearerQuery apiChangeTxn IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.apiKeysRef_getMap,
    RookeryDb.apiKeysRef_setMap, members_keyOf, apiKeysCodec_ref, hmem, hkey, hfilter, hnot, hseq]
  refine ⟨id, fun _ => DbM.wpTotal_mono hact fun a db₁ ⟨hkeys, hpost⟩ => ?_⟩
  have hkeyOf : ∀ e : IdempotencyKeys.Entry, RookeryDb.apiKeysCodec.keyOf e = e.key := fun _ => rfl
  simp [hkeyOf, hkeys, TableMap.insert, TableMap.contains, hkey, hpost]

/-- **A bot's follow is stored and recorded:** with its token and a new `seq`, following another
member, not yet followed and under the follow limit, commits `.followed` with the edge `(n, whom)`,
`lastSeq` at `seq`, and the reply recorded under `keyOf n seq`. -/
theorem api_follow_commits (at_s : Int64) (n : String) (seq : Int64) (whom : Name) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hne : whom.val ≠ n) (hwhom : (db.members.get whom.val).isSome = true)
    (hnew : db.follows.get (n, whom.val) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (apiTxn config at_s n mem.token seq (.follow whom)).wpTotal (fun reply db' =>
      reply = .followed ∧
      db'.follows.get (n, whom.val) = some { follower := n, followee := whom.val } ∧
      (∀ k, k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.follow whom).text,
          answer := apiKeysCodec.payload.encode .followed, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, follows := db.follows, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n seq _ m hmem hname htoken hseq hkey _ ?_
  refine DbM.wpTotal_mono (followTxn_new n whom.val m hne (by simp [hmem]) hwhom hnew hfew)
    fun a db' ⟨ha, hdb⟩ => ?_
  subst ha hdb
  simp +contextual [hmem]

/-- **A bot's first post is stored and recorded** (`postTxn_first`): with its token and a new
`seq` it commits `.posted id` with the post under `(n, id)`, a rate-limit window of one, `lastSeq`
at `seq`, and the reply recorded under `keyOf n seq`. -/
theorem api_post_commits (at_s : Int64) (n : String) (seq : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hposts : ∀ id, db.posts.get (n, id) = none) (hwindow : db.windows.get n = none)
    (hrate : 0 < config.maxPerWindow) :
    (apiTxn config at_s n mem.token seq (.post body)).wpTotal (fun reply db' => ∃ id,
      reply = .posted id ∧
      db'.posts.get (n, id) = some { author := n, id, body := body.val, posted_s := at_s } ∧
      (∀ k, k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
      db'.windows.get n = some { name := n, start_s := at_s, count := 1 } ∧
      (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.post body).text,
          answer := apiKeysCodec.payload.encode (.posted id), created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, posts := db.posts, windows := db.windows,
                 apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n seq _ m hmem hname htoken hseq hkey _ ?_
  refine DbM.wpTotal_mono (postTxn_first config at_s n body.val m (by simp [hmem]) hposts hwindow hrate)
    fun a db' ⟨id, ha, hdb⟩ => ?_
  subst ha hdb
  exact ⟨rfl, id, by simp +contextual [hmem]⟩

/-- **A bot's delete removes its post and is recorded:** with its token and a new `seq` it commits
`.deleted`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`. -/
theorem api_delete_commits (at_s : Int64) (n : String) (seq postId : Int64) (m : Moment)
    {db : RookeryDb} {mem : Member} {p : Post} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hpost : db.posts.get (n, postId) = some p) :
    (apiTxn config at_s n mem.token seq (.delete postId)).wpTotal (fun reply db' =>
      reply = .deleted ∧
      db'.posts.get (n, postId) = none ∧
      (∀ k, k ≠ (n, postId) → db'.posts.get k = db.posts.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.delete postId).text,
          answer := apiKeysCodec.payload.encode .deleted, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, posts := db.posts, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n seq _ m hmem hname htoken hseq hkey _ ?_
  unfold actTxn deleteTxn
  db_wp [RookeryDb.postsRef_getMap, RookeryDb.postsRef_setMap]
  simp +contextual [hmem, hpost, TableMap.contains]

/-- **A bot's unfollow removes the edge and is recorded:** with its token and a new `seq` it
commits `.unfollowed`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`. -/
theorem api_unfollow_commits (at_s : Int64) (n : String) (seq : Int64) (whom : Name) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none) :
    (apiTxn config at_s n mem.token seq (.unfollow whom)).wpTotal (fun reply db' =>
      reply = .unfollowed ∧
      db'.follows.get (n, whom.val) = none ∧
      (∀ k, k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.unfollow whom).text,
          answer := apiKeysCodec.payload.encode .unfollowed, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, follows := db.follows, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n seq _ m hmem hname htoken hseq hkey _ ?_
  unfold actTxn unfollowTxn
  db_wp [RookeryDb.followsRef_getMap, RookeryDb.followsRef_setMap]
  simp +contextual [hmem]

/-! ## What a command that draws an id commits, on any database

`DbM.wpResult`: under the hypotheses, for every clock and every drawn id, the command either
commits with the result and rows stated or aborts with exactly `.idCollision`. A drawn id is not
proved disjoint from the stored rows, so the abort is not ruled out; `logIn_commits`,
`webAct_post_commits` and `api_post_commits` above are the witnesses that the commit is real. -/

/-- A transaction that commits for every drawn id meets any typed-outcome postcondition. -/
private theorem wpResult_of_wpTotal {eff : Effect} {α : Type} {t : DbM eff RookeryDb RookeryError α}
    {post : α → RookeryDb → Prop} {postErr : RookeryError → Prop} {m : Moment} {db : RookeryDb}
    (h : t.wpTotal post m db) : t.wpResult post postErr m db := by
  induction t generalizing db with
  | pure _ => exact h
  | abort _ => exact h.elim
  | moment k ih => exact ih m h
  | freshIdK _ k ih => exact fun id => ih id (h id)
  | read op k ih => exact ih _ h
  | write _ op k ih => exact ih _ h
  | bothK l r k ihl ihr ihk =>
    exact ihl (DbM.wpTotal_mono h fun a db₁ h₁ => ihr (DbM.wpTotal_mono h₁ fun b db₂ h₂ => ihk (a, b) h₂))

/-- The rate-limit window a post by `n` at `at_s` counts in, as `postTxn` reads it: its start and
the posts counted so far. A window that has run out, or none stored, starts a new one at `at_s`. -/
def windowAt (at_s : Int64) (n : String) (db : RookeryDb) : Int64 × Nat :=
  let w := (db.windows.get n).getD { name := n, start_s := at_s, count := 0 }
  if w.start_s.toInt + config.window_s ≤ at_s.toInt then (at_s, 0) else (w.start_s, w.count.toInt.toNat)

/-- `n`'s rate-limit window once a post at `at_s` is counted in it. -/
def windowAfter (at_s : Int64) (n : String) (db : RookeryDb) : Window :=
  { name := n, start_s := (windowAt config at_s n db).1,
    count := Int64.ofNat ((windowAt config at_s n db).2 + 1) }

/-- A member under the rate limit who posts stores the post and counts it in the window, unless
the drawn id is one of `n`'s posts already. -/
private theorem postTxn_commits_or_collides (at_s : Int64) (n body : String) (m : Moment) {db : RookeryDb}
    (hme : (db.members.get n).isSome = true)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (postTxn config at_s n body).wpResult (fun reply db' => ∃ id, reply = .posted id ∧
      db.posts.get (n, id) = none ∧ db' =
      { db with posts := db.posts.upsert (n, id) { author := n, id, body, posted_s := at_s },
                windows := db.windows.upsert n (windowAfter config at_s n db) })
      (fun e => e = .idCollision) m db := by
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp hme
  unfold postTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.windowsRef_getMap, RookeryDb.windowsRef_setMap,
    RookeryDb.postsRef_getMap, RookeryDb.postsRef_setMap, posts_keyOf, windows_keyOf, hme]
  refine ⟨(fun hc => nomatch hc), fun _ => ⟨fun hc => absurd hc (Nat.not_le.mpr hunder),
    fun _ id hins => ⟨id, rfl, ?_⟩⟩⟩
  unfold TableMap.insert at hins ⊢
  cases hc : db.posts.contains (n, id) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hins ⊢
  exact ⟨by simpa [TableMap.contains_eq_isSome] using hc, rfl⟩

/-- `webActTxn_open` for typed outcomes: with an open session of `n`'s, `webActTxn` commits or
aborts as `actTxn` does. -/
private theorem webActTxn_open_result (at_s : Int64) (n : String) (sid : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (post : Option ActReply → RookeryDb → Prop)
    (postErr : RookeryError → Prop)
    (hact : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid → s.get k = db.sessions.get k) →
      (actTxn config at_s n op).wpResult (fun a db' => post (some a) db') postErr m { db with sessions := s }) :
    (webActTxn config at_s n sid op).wpResult post postErr m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold webActTxn
  rw [DbM.bind_eq, DbM.wpResult_bind]
  refine DbM.wpResult_mono (wpResult_of_wpTotal (sessionTxn_open config at_s n sid m hget hid huser hlive))
    (fun ok db₁ ⟨hok, hdb⟩ => ?_) fun _ he => he
  subst hok
  simp only [↓reduceIte]
  db_wp
  rcases hdb with rfl | rfl
  · exact hact _ fun _ _ => rfl
  · exact hact _ fun k hk => by simp [hk]

/-- **A signed-in member's post under the rate limit is stored, or the drawn id collides.** On any
database where `n` has an open session and fewer than `maxPerWindow` posts counted in the window
`windowAt` reads, the action either commits `.posted id` for an id none of `n`'s posts held, with
the post under `(n, id)` and the window counting it (`windowAfter`), only those two rows and the
session's time of last use changing, or aborts `.idCollision`. That the drawn id is free is not
proved, so the abort is not ruled out; `webAct_post_commits` is the witness of a commit. -/
theorem webAct_post_commits_or_collides (at_s : Int64) (n : String) (sid : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (hme : (db.members.get n).isSome = true)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (webActTxn config at_s n sid (.post body)).wpResult (fun reply db' => ∃ id,
      reply = some (.posted id) ∧
      db.posts.get (n, id) = none ∧
      db'.posts.get (n, id) = some { author := n, id, body := body.val, posted_s := at_s } ∧
      (∀ k, k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
      db'.windows.get n = some (windowAfter config at_s n db) ∧
      (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
      (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
      { db' with posts := db.posts, windows := db.windows, sessions := db.sessions } = db)
      (fun e => e = .idCollision) m db := by
  refine webActTxn_open_result config at_s n sid _ m hopen _ _ fun s hs => ?_
  refine DbM.wpResult_mono (postTxn_commits_or_collides config at_s n body.val m (db := { db with sessions := s })
    hme hunder) (fun a db' ⟨id, ha, hfree, hdb⟩ => ⟨id, ?_⟩) fun _ he => he
  subst ha hdb
  simp +contextual [hs, hfree, windowAfter, windowAt]

/-- `apiTxn_fresh` for typed outcomes: with `n`'s token and a new `seq`, `apiTxn` commits or aborts
as `actTxn` does, then moves `lastSeq`, drops the last change's key and records the reply. -/
private theorem apiTxn_fresh_result (at_s : Int64) (n : String) (seq : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ActReply → RookeryDb → Prop) (postErr : RookeryError → Prop)
    (hact : (actTxn config at_s n op).wpResult (fun a db₁ => db₁.apiKeys = db.apiKeys ∧ post a { db₁ with
      members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
      apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
        { key := keyOf n seq, requestHash := op.text, answer := apiKeysCodec.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms } }) postErr m db) :
    (apiTxn config at_s n mem.token seq op).wpResult post postErr m db := by
  subst hname
  have hfilter : Option.filter (fun m : Member => decide (m.token ≠ 0 ∧ mem.token = m.token)) (some mem) =
      some mem := by simp [Option.filter, htoken]
  have hnot : ¬seq < mem.lastSeq := Int64.lt_asymm hseq
  unfold apiTxn bearerQuery apiChangeTxn IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.apiKeysRef_getMap,
    RookeryDb.apiKeysRef_setMap, members_keyOf, apiKeysCodec_ref, hmem, hkey, hfilter, hnot, hseq]
  refine ⟨False.elim, fun _ => DbM.wpResult_mono hact (fun a db₁ ⟨hkeys, hpost⟩ => ?_) fun _ he => he⟩
  have hkeyOf : ∀ e : IdempotencyKeys.Entry, RookeryDb.apiKeysCodec.keyOf e = e.key := fun _ => rfl
  simp [hkeyOf, hkeys, TableMap.insert, TableMap.contains, hkey, hpost]

/-- **A bot's post under the rate limit is stored and recorded, or the drawn id collides.** On any
database where `n` holds the token, `seq` is new and fewer than `maxPerWindow` posts are counted in
the window `windowAt` reads, the call either commits `.posted id` for an id none of `n`'s posts
held, with the post under `(n, id)`, the window counting it (`windowAfter`), `lastSeq` at `seq` and
the reply recorded under `keyOf n seq`, or aborts `.idCollision`. That the drawn id is free is not
proved, so the abort is not ruled out; `api_post_commits` is the witness of a commit. -/
theorem api_post_commits_or_collides (at_s : Int64) (n : String) (seq : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (apiTxn config at_s n mem.token seq (.post body)).wpResult (fun reply db' => ∃ id,
      reply = .posted id ∧
      db.posts.get (n, id) = none ∧
      db'.posts.get (n, id) = some { author := n, id, body := body.val, posted_s := at_s } ∧
      (∀ k, k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
      db'.windows.get n = some (windowAfter config at_s n db) ∧
      (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.post body).text,
          answer := apiKeysCodec.payload.encode (.posted id), created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, posts := db.posts, windows := db.windows,
                 apiKeys := db.apiKeys } = db)
      (fun e => e = .idCollision) m db := by
  refine apiTxn_fresh_result config at_s n seq _ m hmem hname htoken hseq hkey _ _ ?_
  refine DbM.wpResult_mono (postTxn_commits_or_collides config at_s n body.val m (by simp [hmem]) hunder)
    (fun a db' ⟨id, ha, hfree, hdb⟩ => ?_) fun _ he => he
  subst ha hdb
  exact ⟨rfl, id, by simp +contextual [hmem, hfree]⟩

/-- The sessions table once each of `ss` is closed. -/
private def closeAll (ss : List Auth.Rows.SessionRow) (t : TableMap Int64 Auth.Rows.SessionRow) :
    TableMap Int64 Auth.Rows.SessionRow :=
  ss.foldl (fun t s => (t.deleteReturning s.id).2) t

private theorem get_closeAll (ss : List Auth.Rows.SessionRow) (t : TableMap Int64 Auth.Rows.SessionRow)
    (k : Int64) : (closeAll ss t).get k = if ss.any (·.id == k) then none else t.get k := by
  induction ss generalizing t with
  | nil => rfl
  | cons s rest ih =>
    change (closeAll rest (t.deleteReturning s.id).2).get k = _
    rw [ih, TableMap.get_deleteReturning_snd, List.any_cons]
    by_cases hk : k = s.id
    · simp [hk]
    · have hne : ¬ s.id = k := fun h => hk h.symm
      simp [hk, hne]

/-- Closing sessions never aborts: it leaves `closeAll` of them. -/
private theorem closeAll_wpResult (ss : List Auth.Rows.SessionRow) (post : Unit → RookeryDb → Prop)
    (postErr : RookeryError → Prop) (m : Moment) (db : RookeryDb)
    (h : post () { db with sessions := closeAll ss db.sessions }) :
    (ss.forM fun s => Auth.Rows.Sessions.close (E := RookeryError) RookeryDb.sessionsRef s.id).wpResult
      post postErr m db := by
  induction ss generalizing db with
  | nil => exact h
  | cons s rest ih =>
    change (DbM.bind (Auth.Rows.Sessions.close RookeryDb.sessionsRef s.id) fun _ => rest.forM _).wpResult _ _ m db
    unfold Auth.Rows.Sessions.close
    db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap]
    exact ih _ h

/-- Opening a session on any database: unless the drawn id is a stored session's, the session is
stored under it and then the sessions `closed` are closed. Each of those is one of `n`'s, and there
is none when `n` held fewer than `maxSessions`. -/
private theorem openSessionTxn_commits_or_collides (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb} :
    (openSessionTxn config at_s n).wpResult (fun sid db' => db.sessions.get sid = none ∧
      ∃ closed : List Auth.Rows.SessionRow,
        (∀ s ∈ closed, s.user = n ∧ ∃ k, (db.sessions.upsert sid
          { id := sid, user := n, started_s := at_s, used_s := at_s }).get k = some s) ∧
        (db.sessions.countWhere (fun s => s.user == n) < config.maxSessions → closed = []) ∧
        db' = { db with sessions := closeAll closed (db.sessions.upsert sid
          { id := sid, user := n, started_s := at_s, used_s := at_s }) })
      (fun e => e = .idCollision) m db := by
  unfold openSessionTxn Auth.Rows.Sessions.create Auth.Rows.Sessions.ofUser
  db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap, sessions_keyOf]
  intro id hins
  have hfree : db.sessions.contains id = false := by
    unfold TableMap.insert at hins
    cases hc : db.sessions.contains id <;> simp [hc] at hins ⊢
  rw [show ∀ row, (db.sessions.insert id row).2 = db.sessions.upsert id row from fun _ => by
    simp [TableMap.insert, hfree]]
  refine closeAll_wpResult _ _ _ m _ ⟨by simpa [TableMap.contains_eq_isSome] using hfree, _,
    fun s hs => ?_, fun hroom => ?_, rfl⟩
  · obtain ⟨hk, huser⟩ := mem_scanInOrder (List.mem_mergeSort.mp (mem_of_mem_take hs))
    exact ⟨beq_iff_eq.mp huser, hk⟩
  · have hcount := TableMap.countWhere_upsert_le db.sessions id
      { id, user := n, started_s := at_s, used_s := at_s } (fun s => s.user == n)
    rw [TableMap.countWhere_eq_length_filter] at hcount
    have hlen : ∀ limit, ((db.sessions.upsert id { id, user := n, started_s := at_s, used_s := at_s }).scanInOrder
        (fun s => s.user == n) (OrderBy.pk (t := RookeryDb.sessionsRef.codec)).before limit).length ≤
        config.maxSessions := fun limit => by
      unfold TableMap.scanInOrder
      rw [List.length_take, List.length_mergeSort]
      split at hcount <;> omega
    exact (congrArg (List.take · _) (Nat.sub_eq_zero_of_le (hlen _))).trans (List.take_zero)

/-- What `openSessionTxn_commits_or_collides` leaves of the sessions: none but the stored ones and
the new one, every other account's, and with room for the new one all of them. -/
private theorem sessions_after_open {n : String} {sid : Int64} {row : Auth.Rows.SessionRow}
    {db : RookeryDb} {closed : List Auth.Rows.SessionRow} {limit : Nat} (hkeyed : SessionsKeyed db)
    (hrow : row.id = sid ∧ row.user = n) (hfree : db.sessions.get sid = none)
    (hclosed : ∀ s ∈ closed, s.user = n ∧ ∃ k, (db.sessions.upsert sid row).get k = some s)
    (hroom : db.sessions.countWhere (fun s => s.user == n) < limit → closed = []) :
    let after := closeAll closed (db.sessions.upsert sid row)
    (∀ k r, after.get k = some r → db.sessions.get k = some r ∨ (k = sid ∧ r = row)) ∧
    (∀ k r, db.sessions.get k = some r → r.user ≠ n → after.get k = some r) ∧
    (db.sessions.countWhere (fun s => s.user == n) < limit →
      after.get sid = some row ∧ ∀ k, k ≠ sid → after.get k = db.sessions.get k) := by
  intro after
  have hget : ∀ k, after.get k =
      if closed.any (·.id == k) then none else (db.sessions.upsert sid row).get k := get_closeAll closed _
  refine ⟨fun k r h => ?_, fun k r h hne => ?_, fun hr => ?_⟩
  · rw [hget] at h
    split at h
    · cases h
    · rw [TableMap.get_upsert] at h
      by_cases hk : k = sid
      · subst hk; simp at h; exact .inr ⟨rfl, h.symm⟩
      · simp [hk] at h; exact .inl h
  · have hk : k ≠ sid := fun e => by subst e; rw [hfree] at h; cases h
    have hnot : closed.any (·.id == k) = false := by
      rw [List.any_eq_false]
      intro s hs hid
      obtain ⟨hu, k', hk'⟩ := hclosed s hs
      rw [TableMap.get_upsert] at hk'
      by_cases hks : k' = sid
      · subst hks; simp at hk'; subst hk'; exact hk ((beq_iff_eq.mp hid).symm.trans hrow.1)
      · simp [hks] at hk'
        have hkk : k' = k := (hkeyed k' s hk').symm.trans (beq_iff_eq.mp hid)
        subst hkk; rw [h] at hk'; cases hk'; exact hne hu
    rw [hget]
    simp [hnot, TableMap.get_upsert, hk, h]
  · have hc := hroom hr
    subst hc
    exact ⟨by simp [after, closeAll], fun k hk => by simp [after, closeAll, hk]⟩

/-- **A right password at an unlocked account logs in, or the drawn id collides.** On any database
whose sessions are stored under their own ids (`SessionsKeyed`, part of `Valid`), for a member
whose stored hash is the one checked and who is not locked out at `at_s`, the log-in either commits
`.loggedIn sid at_s` for an id no stored session held, with the member's hash replaced by `rehash`
if there is one and only `n`'s member and failure rows and the sessions written, or aborts
`.idCollision`. Of the sessions: none appears but the new one, and no other account's is closed.
While `n` holds fewer than `maxSessions`, the new session is stored and every other is as it was.
At the limit the log-in also closes sessions of `n`'s, oldest by start and then id, and which is
**not pinned down**: nothing here says the new session is not among them, as it is when
`maxSessions = 0` or when `n`'s other sessions all began later (a clock set back) or in the same
second under greater ids. That the drawn id is free is not proved either, so the abort is not ruled
out; `logIn_commits` is the witness of a commit. -/
theorem logIn_commits_or_collides (at_s : Int64) (n : String) (rehash : Option String) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (hunlocked : ∀ r, db.failures.get n = some r → Auth.Rows.Failures.isLocked config.failures r at_s = false)
    (hkeyed : SessionsKeyed db) :
    (logInTxn config at_s n (.right mem.hash rehash)).wpResult (fun res db' =>
      ∃ sid, res = .loggedIn sid at_s ∧
        db.sessions.get sid = none ∧
        (∀ k r, db'.sessions.get k = some r → db.sessions.get k = some r ∨
          (k = sid ∧ r = { id := sid, user := n, started_s := at_s, used_s := at_s })) ∧
        (∀ k r, db.sessions.get k = some r → r.user ≠ n → db'.sessions.get k = some r) ∧
        (db.sessions.countWhere (fun s => s.user == n) < config.maxSessions →
          db'.sessions.get sid = some { id := sid, user := n, started_s := at_s, used_s := at_s } ∧
          ∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
        db'.members.get n = some { mem with hash := rehash.getD mem.hash } ∧
        (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
        (∀ k, k ≠ n → db'.failures.get k = db.failures.get k) ∧
        { db' with members := db.members, failures := db.failures, sessions := db.sessions } = db)
      (fun e => e = .idCollision) m db := by
  subst hname
  have hnot : Auth.Rows.Failures.isLocked config.failures (((db.failures.get mem.name).map fun r =>
      { r with user := mem.name }).getD (Auth.Rows.AttemptsRow.of mem.name {})) at_s = false := by
    cases hg : db.failures.get mem.name with
    | none => rfl
    | some r => exact hunlocked r hg
  have hkey : ∀ cur, RookeryDb.failuresRef.codec.keyOf
      (Auth.Rows.Failures.succeedRow config.failures mem.name cur at_s) = mem.name := fun cur => by
    change (Auth.Rows.Failures.succeedRow config.failures mem.name cur at_s).user = mem.name
    unfold Auth.Rows.Failures.succeedRow; split <;> rfl
  unfold logInTxn memberWithTxn Auth.Rows.Failures.locked Auth.Rows.Failures.succeeded
    Auth.Rows.Failures.readRow
  cases rehash <;>
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.failuresRef_getMap,
    RookeryDb.failuresRef_setMap, members_keyOf, hmem, hnot, hkey, Checked.stored]
  all_goals
    simp only [Option.map_some, false_imp_iff, not_false_eq_true, true_imp_iff, true_and, and_true,
      not_true_eq_false]
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    refine DbM.wpResult_mono (openSessionTxn_commits_or_collides config at_s _ m)
      (fun sid db' ⟨hfree, closed, hclosed, hroom, hdb⟩ => ?_) (fun _ he => he) <;>
    subst hdb <;>
    obtain ⟨h1, h2, h3⟩ := sessions_after_open (db := db) (n := mem.name) (limit := config.maxSessions)
      (row := { id := sid, user := mem.name, started_s := at_s, used_s := at_s })
      hkeyed ⟨rfl, rfl⟩ hfree hclosed hroom <;>
    exact ⟨sid, rfl, hfree, h1, h2, h3, by simp +contextual [hmem]⟩

/-! ## Whole-program SQL simulation (`App.Spec.invariant_sql`) -/

/-- Every raw database the store reaches, running as SQL every transaction rookery writes with
(`spec`), stores a `Valid` `RookeryDb`. -/
theorem social_invariant_sql :
    (DbM.Semantics.sqlSpec (spec config).alphabet (Db.Sql.State.empty RookeryDb.schema)).Invariant
      (fun w => ∃ s : RookeryDb, DbState.Stores w.db s ∧ Valid config s) :=
  App.Spec.invariant_sql RookeryDb.stores_empty (valid_empty config)
    (.of_commands rfl rfl (cmdHandler_preserves_valid config))

end Rookery
