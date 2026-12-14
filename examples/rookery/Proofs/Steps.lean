import Proofs.Invariants

/-! Each of rookery's transactions keeps `StepOk`: `Valid`, no member removed, every other account's rows unchanged (`cmd_stepOk`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-! ## Atomic table-write `StepOk` lemmas -/


private theorem members_grow_stepOk {config} {v : Option String} {n : Name} {db : RookeryDb} (h : Valid.Get config db)
    (ms : TableMap Name Member)
    (hgrow : ∀ a, (db.members.get a).isSome = true → (ms.get a).isSome = true)
    (hother : ∀ k, k ≠ n → ms.get k = db.members.get k)
    (hkeyed : ∀ k m, ms.get k = some m → m.name = k) :
    StepOk config n v db (RookeryDb.membersRef.setMap db ms) :=
  ⟨⟨h.1, fun k p hp => hgrow p.author (h.2.1 k p hp),
    fun k f hf => ⟨hgrow f.follower (h.2.2.1 k f hf).1, hgrow f.followee (h.2.2.1 k f hf).2⟩,
    hkeyed, h.2.2.2.2⟩,
   hgrow, { members := hother }⟩

theorem members_replace_stepOk {config} {v : Option String} {n : Name} {db : RookeryDb} (h : Valid.Get config db)
    (row : Member) (hv : row.name = n) :
    StepOk config n v db (RookeryDb.membersRef.setMap db (db.members.update row.name (fun _ => row)).2) := by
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

private theorem failures_upsert_stepOk {config} {n : Name} {key : String} {db : RookeryDb}
    (h : Valid.Get config db) (r : FailedLogIns) (hb : r.count.toInt ≤ config.maxFailures.toInt)
    (hroom : db.failures.contains key = true ∨ db.failures.size < config.maxVisitors) :
    StepOk config n (some key) db (RookeryDb.failuresRef.setMap db (db.failures.upsert key r)) := by
  refine ⟨⟨⟨h.1.1, fun u row hget => ?_, ?_⟩, h.2.1, h.2.2⟩, fun _ ha => ha, { failures := ?_ }⟩
  · simp only [RookeryDb.failuresRef_setMap] at hget; rw [TableMap.get_upsert] at hget
    by_cases heq : u = key
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget; subst hget; exact hb
    · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget
      exact h.1.2.1 u row hget
  · simp only [RookeryDb.failuresRef_setMap]
    rcases hroom with hc | hlt
    · exact Nat.le_trans (TableMap.size_upsert_of_contains hc r) h.1.2.2
    · exact Nat.le_trans (TableMap.size_upsert_le _ _ _) hlt
  · intro k hk
    have hne : k ≠ key := fun heq => hk (heq ▸ rfl)
    simp only [RookeryDb.failuresRef_setMap]; rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hne]

private theorem apiKeys_delete_stepOk {config} {v : Option String} {n : Name} {db : RookeryDb} (h : Valid.Get config db) (seq : Seq) :
    StepOk config n v db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.deleteReturning (keyOf n seq)).2) :=
  ⟨h, fun _ ha => ha,
   { apiKeys := fun k hk => by
       simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_deleteReturning_snd]
       simp [beq_eq_false_iff_ne.mpr (hk seq)] }⟩

private theorem apiKeys_insert_stepOk {config} {v : Option String} {n : Name} {db : RookeryDb} (h : Valid.Get config db)
    (seq : Seq) (e : IdempotencyKeys.Entry) (he : e.key = keyOf n seq) :
    StepOk config n v db (RookeryDb.apiKeysRef.setMap db (db.apiKeys.insert e.key e).2) :=
  ⟨h, fun _ ha => ha,
   { apiKeys := fun k hk => by
       simp only [RookeryDb.apiKeysRef_setMap]; rw [TableMap.get_insert_snd, he]
       simp [beq_eq_false_iff_ne.mpr (hk seq)] }⟩

/-! ## Session, auth, and social transaction preservation via `db_wp` -/

private theorem close_stepOk {config} {v : Option String} (n : Name) (sid : Int64) (m : Moment) {db : RookeryDb}
    (h : Valid.Get config db) (hown : ∀ r, db.sessions.get sid = some r → r.user = n) :
    (Auth.Rows.Sessions.close (E := RookeryError) RookeryDb.sessionsRef sid).wp
      (fun _ db' => StepOk config n v db db') m db := by
  rw [Auth.Rows.Sessions.wp_close]
  refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => h.2.2.2.2 k s (TableMap.get_deleteReturning_mem hs)⟩,
    fun _ ha => ha,
    { sessionsFwd := fun k r hget hne => ?_
      sessionsBwd := fun _ _ hget _ => TableMap.get_deleteReturning_mem hget }⟩
  simp only [RookeryDb.sessionsRef_setMap, RookeryDb.sessionsRef_getMap, TableMap.get_deleteReturning_snd]
  have hkne : k ≠ sid := fun heq => hne (hown r (heq ▸ hget))
  simp [beq_eq_false_iff_ne.mpr hkne, hget]

/-- A live session's row touched at `at_s` keeps the step, and the session still the member's. -/
private theorem touch_stepOk {config} {v : Option String} (n : Name) (sid at_s : Int64) {db : RookeryDb}
    (h : Valid.Get config db) (hown : ∀ r, db.sessions.get sid = some r → r.user = n)
    (r : Auth.Rows.SessionRow) (hget : (RookeryDb.sessionsRef.getMap db).get sid = some r) :
    StepOk config n v db (RookeryDb.sessionsRef.setMap db ((RookeryDb.sessionsRef.getMap db).update
        (RookeryDb.sessionsRef.codec.keyOf { r with used_s := max at_s r.used_s })
        (fun _ => { r with used_s := max at_s r.used_s })).2) ∧
      ∀ s', (RookeryDb.sessionsRef.setMap db ((RookeryDb.sessionsRef.getMap db).update
        (RookeryDb.sessionsRef.codec.keyOf { r with used_s := max at_s r.used_s })
        (fun _ => { r with used_s := max at_s r.used_s })).2).sessions.get sid = some s' →
        s'.user = n := by
  have hget' : db.sessions.get sid = some r := hget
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

private theorem accepts_stepOk {config} {v : Option String} (n : Name) (sid at_s : Int64) (m : Moment) {db : RookeryDb}
    (h : Valid.Get config db) (hown : ∀ r, db.sessions.get sid = some r → r.user = n) :
    (Auth.Rows.Sessions.accepts (E := RookeryError) config.sessions RookeryDb.sessionsRef sid at_s).wp
      (fun _ db₁ => StepOk config n v db db₁ ∧ ∀ r, db₁.sessions.get sid = some r → r.user = n) m db := by
  refine Auth.Rows.Sessions.wp_accepts config.sessions RookeryDb.sessionsRef sid at_s _ m db
    (fun _ => ⟨stepOk_refl n h, hown⟩)
    (fun r hget _ => ⟨⟨stepOk_refl n h, hown⟩, fun _ => touch_stepOk n sid at_s h hown r hget⟩)
    (fun _ _ _ => ?_)
  · have hclose : StepOk config n v db
        (RookeryDb.sessionsRef.setMap db ((RookeryDb.sessionsRef.getMap db).deleteReturning sid).2) := by
      have := close_stepOk (v := v) n sid m h hown
      rwa [Auth.Rows.Sessions.wp_close] at this
    refine ⟨hclose, fun s' hs' => ?_⟩
    simp [RookeryDb.sessionsRef_setMap, TableMap.get_deleteReturning_snd] at hs'

private theorem sessionTxn_owner_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment)
    {db : RookeryDb} (h : Valid.Get config db) :
    (sessionTxn config at_s n sid).wp
      (fun ok db₁ => StepOk config n v db db₁ ∧ (ok = true → ∀ r, db₁.sessions.get sid.val = some r → r.user = n))
      m db := by
  unfold sessionTxn
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, RookeryDb.sessionsRef_getMap]
  cases hg : db.sessions.get sid.val with
  | none => exact ⟨stepOk_refl n h, fun hok => by cases hok⟩
  | some r =>
    dsimp only
    by_cases hrn : r.user = n
    · simp only [hrn, ↓reduceIte]
      have hown : ∀ s, db.sessions.get sid.val = some s → s.user = n := fun s hs => by
        rw [hg, Option.some.injEq] at hs; exact hs ▸ hrn
      rw [DbM.bind_eq, DbM.wp_bind]
      exact DbM.wp_mono (accepts_stepOk n sid.val at_s m h hown) fun _ _ ⟨h₁, hown₁⟩ =>
        ⟨h₁, fun _ => hown₁⟩
    · simp only [hrn, ↓reduceIte]
      exact ⟨stepOk_refl n h, fun hok => by cases hok⟩

private theorem sessionTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment)
    {db : RookeryDb} (h : Valid.Get config db) :
    (sessionTxn config at_s n sid).wp (fun _ db' => StepOk config n v db db') m db :=
  DbM.wp_mono (sessionTxn_owner_stepOk at_s n sid m h) fun _ _ h₁ => h₁.1

/-- A new session of the member's, under an id no session holds, keeps the step. -/
private theorem insertSession_stepOk {config} {v : Option String} (n : Name) (id at_s : Int64) {db : RookeryDb}
    (h : Valid.Get config db) :
    StepOk config n v db (RookeryDb.sessionsRef.setMap db
      (db.sessions.insert id { id, user := n, started_s := at_s, used_s := at_s }).2) := by
  refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k s hs => ?_⟩, fun _ ha => ha,
    { sessionsFwd := fun sid r hget hne => ?_
      sessionsBwd := fun sid r' hget' hne => ?_ }⟩
  · rcases TableMap.get_insert_mem hs with ⟨rfl, rfl⟩ | hold
    · rfl
    · exact h.2.2.2.2 k s hold
  · simp only [RookeryDb.sessionsRef_setMap, TableMap.get_insert_snd]
    split
    · exact hget
    · next hnot =>
      have hne_id : sid ≠ id := fun heq => hnot (heq ▸ (TableMap.contains_iff_exists_get _ _).mpr ⟨r, hget⟩)
      simp [beq_eq_false_iff_ne.mpr hne_id, hget]
  · rcases TableMap.get_insert_mem hget' with ⟨_, rfl⟩ | hold
    · exact absurd rfl hne
    · exact hold

theorem openSessionTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (openSessionTxn config at_s n).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold openSessionTxn
  db_wp [Auth.Rows.Sessions.ofUser]
  intro id _
  let row : Auth.Rows.SessionRow := { id, user := n, started_s := at_s, used_s := at_s }
  let db₁ := RookeryDb.sessionsRef.setMap db (db.sessions.insert id row).2
  have h1 : StepOk config n v db db₁ := insertSession_stepOk n id at_s h
  let I (d : RookeryDb) : Prop :=
    StepOk config n v db d ∧ ∀ k r, d.sessions.get k = some r → db₁.sessions.get k = some r
  refine DbM.wp_mono (DbM.wp_forM _ _ I m db₁ ⟨h1, fun _ _ hg => hg⟩ fun s hs db' ⟨hstep, hsub⟩ => ?_)
    fun _ _ hI => hI.1
  obtain ⟨⟨k, hget₁⟩, huser⟩ := TableMap.mem_scanInOrder (List.mem_mergeSort.mp (List.mem_of_mem_take hs))
  have hsid : s.id = k := h1.1.2.2.2.2 k s hget₁
  have hget_sid : db₁.sessions.get s.id = some s := hsid ▸ hget₁
  have hsn : s.user = n := beq_iff_eq.mp huser
  have hown : ∀ r, db'.sessions.get s.id = some r → r.user = n := fun r hr => by
    have := hsub s.id r hr
    rw [hget_sid, Option.some.injEq] at this
    exact this ▸ hsn
  rw [Auth.Rows.Sessions.wp_close]
  have hclose : StepOk config n v db' (RookeryDb.sessionsRef.setMap db' ((RookeryDb.sessionsRef.getMap db').deleteReturning s.id).2) := by
    have := close_stepOk (v := v) n s.id m hstep.1 hown
    rwa [Auth.Rows.Sessions.wp_close] at this
  exact ⟨stepOk_trans hstep hclose, fun k' r' hr' => hsub k' r' (TableMap.get_deleteReturning_mem hr')⟩

private theorem signUpTxn_stepOk {config} {v : Option String} (n : Name) (hash : PasswordHash) (kind : Kind) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (signUpTxn config n hash kind).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold signUpTxn
  db_wp
  refine ⟨fun _ => stepOk_refl n h, fun _ => ⟨fun _ => stepOk_refl n h, fun _ => ?_⟩⟩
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

private theorem logInTxn_stepOk {config} (at_s : Int64) (n : Name) (visitor : Visitor)
    (checked : Checked) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (logInTxn config at_s n visitor checked).wp
      (fun _ db' => StepOk config n (some visitor.key) db db') m db := by
  unfold logInTxn memberWithTxn
  db_wp
  intro _
  refine ⟨fun _ => stepOk_refl n h, fun hnot => ⟨fun _ => stepOk_refl n h, fun hroom => ?_⟩⟩
  have hnot' : FailedLogIns.locked config at_s (db.failures.get visitor.key) = false := by
    simpa using hnot
  have hroom' : db.failures.contains visitor.key = true ∨ db.failures.size < config.maxVisitors := by
    cases hg : db.failures.get visitor.key with
    | some r => exact .inl ((TableMap.contains_iff_exists_get _ _).mpr ⟨r, hg⟩)
    | none =>
      have hcount : db.failures.countWhere (WhereClause.true_ (t := RookeryDb.failuresCodec)).eval =
          db.failures.size :=
        TableMap.countWhere_true _
      simp only [hg, Option.isNone_none, Bool.true_and, decide_eq_true_eq, hcount] at hroom
      exact .inr (Nat.lt_of_not_le hroom)
  have hwrong : (DbM.bind (RookeryDb.failuresRef.upsert_
      (FailedLogIns.step config visitor.key at_s (db.failures.get visitor.key)))
      fun _ => DbM.pure (LogInResult.refused .wrong) : TxnM RookeryDb RookeryError LogInResult).wp
      (fun _ d => StepOk config n (some visitor.key) db d) m db := by
    db_wp
    exact failures_upsert_stepOk h _ (FailedLogIns.step_bounded hnot').2 hroom'
  cases hg : db.members.get n with
  | none => exact hwrong
  | some mem =>
    have hname : mem.name = n := h.2.2.2.1 n mem hg
    cases checked with
    | wrong _ => exact hwrong
    | right _ rehash =>
      cases rehash with
      | none => exact wp_stepOk_bind (openSessionTxn_stepOk at_s n m h) fun _ _ h₂ => by db_wp; exact stepOk_refl n h₂.1
      | some hash =>
        exact wp_stepOk_bind (by db_wp; exact members_replace_stepOk h { mem with hash } hname)
          fun _ _ h₂ => wp_stepOk_bind (openSessionTxn_stepOk at_s n m h₂.1) fun _ _ h₃ => by db_wp; exact stepOk_refl n h₃.1

private theorem postTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (body : Body) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (postTxn config at_s n body).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold postTxn
  db_wp
  refine ⟨fun _ => stepOk_refl n h, fun hnotnone => ?_⟩
  have hmem : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hnotnone ⊢
  cases hs : Window.step config n at_s (db.windows.get n) with
  | none => exact stepOk_refl n h
  | some w =>
    obtain ⟨hwn, hwle⟩ := Window.step_some hs
    dsimp only
    db_wp
    refine fun id _ => ⟨⟨⟨fun k row hw => ?_, h.1.2⟩, fun k p hp => ?_, h.2.2⟩, fun _ ha => ha,
      { posts := fun k hk => ?_, windows := fun k hk => ?_ }⟩
    · rw [hwn, TableMap.get_upsert] at hw
      by_cases hkeq : k = n
      · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw; subst hw; exact hwle
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hw; exact h.1.1 k row hw
    · rw [TableMap.get_insert_snd] at hp
      by_cases hkeq : k = (n, id)
      · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte] at hp; split at hp
        · exact h.2.1 (n, id) p hp
        · simp only [Option.some.injEq] at hp; subst hp; exact hmem
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hp
        exact h.2.1 k p hp
    · rw [TableMap.get_insert_snd]
      simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, id) from fun heq => hk (congrArg Prod.fst heq))]
    · rw [hwn, TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hk]

private theorem deleteTxn_stepOk {config} {v : Option String} (n : Name) (postId : PostId) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (deleteTxn n postId).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold deleteTxn; db_wp
  have hdel : StepOk config n v db (RookeryDb.postsRef.setMap db (db.posts.deleteReturning (n, postId.val)).2) :=
    ⟨⟨h.1, fun k p hp => by
        simp only [RookeryDb.postsRef_setMap] at hp; rw [TableMap.get_deleteReturning_snd] at hp
        split at hp
        · cases hp
        · exact h.2.1 k p hp, h.2.2⟩,
     fun _ ha => ha,
     { posts := fun k hk => by
         simp only [RookeryDb.postsRef_setMap]; rw [TableMap.get_deleteReturning_snd]
         simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, postId.val) from fun heq => hk (congrArg Prod.fst heq))] }⟩
  exact ⟨fun _ => hdel, fun _ => hdel⟩

private theorem followTxn_stepOk {config} {v : Option String} (n whom : Name) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (followTxn n whom).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold followTxn; split
  · db_wp; exact stepOk_refl n h
  · db_wp
    refine ⟨fun _ => stepOk_refl n h, fun _ => ⟨fun _ => stepOk_refl n h, fun hboth =>
      ⟨fun _ => stepOk_refl n h, fun _ => ?_⟩⟩⟩
    have hme : (db.members.get n).isSome = true := by cases hg : db.members.get n <;> simp [hg] at hboth ⊢
    have hwh : (db.members.get whom).isSome = true := by cases hg : db.members.get whom <;> simp [hg] at hboth ⊢
    refine ⟨⟨h.1, h.2.1, fun k f hf => ?_, h.2.2.2⟩, fun _ ha => ha, { follows := fun k hk => ?_ }⟩
    · rw [TableMap.get_insert_snd] at hf
      by_cases hkeq : k = (n, whom)
      · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte] at hf; split at hf
        · exact h.2.2.1 (n, whom) f hf
        · simp only [Option.some.injEq] at hf; subst hf; exact ⟨hme, hwh⟩
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hf; exact h.2.2.1 k f hf
    · rw [TableMap.get_insert_snd]
      simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))]

private theorem unfollowTxn_stepOk {config} {v : Option String} (n whom : Name) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (unfollowTxn n whom).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold unfollowTxn; db_wp
  exact ⟨⟨h.1, h.2.1, fun k f hf => by
      rw [TableMap.get_deleteReturning_snd] at hf
      split at hf
      · cases hf
      · exact h.2.2.1 k f hf, h.2.2.2⟩,
    fun _ ha => ha,
    { follows := fun k hk => by
        rw [TableMap.get_deleteReturning_snd]
        simp [beq_eq_false_iff_ne.mpr (show k ≠ (n, whom) from fun heq => hk (congrArg Prod.fst heq))] }⟩

private theorem actTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (actTxn config at_s n op).wp (fun _ db' => StepOk config n v db db') m db := by
  cases op with
  | post body => exact postTxn_stepOk at_s n body m h
  | delete pid => exact deleteTxn_stepOk n pid m h
  | follow whom => exact followTxn_stepOk n whom m h
  | unfollow whom => exact unfollowTxn_stepOk n whom m h

private theorem apiChangeTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (mem : Member) (hname : mem.name = n)
    (seq : Seq) (op : Action) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (apiChangeTxn config at_s n mem seq op).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold apiChangeTxn
  refine apiKeysCodec.wp_once (keyOf n seq) op.text _ _ _ m db
    (fun _ _ _ _ _ => stepOk_refl n h) fun _ => ?_
  have hbody : (do
      let reply ← actTxn config at_s n op
      if mem.lastSeq.val < seq.val then
        RookeryDb.apiKeysRef.delete_ (keyOf n mem.lastSeq)
        RookeryDb.membersRef.replace_ { mem with lastSeq := seq }
      return reply : TxnM RookeryDb RookeryError ActReply).wp (fun _ d => StepOk config n v db d) m db := by
    refine wp_stepOk_bind (actTxn_stepOk at_s n op m h) fun _ db₂ h₂ => ?_
    by_cases hlt : mem.lastSeq.val < seq.val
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

/-- A command under a session keeps `StepOk` when its body does, from a database the session
check left, where an open session is the account's. -/
private theorem withSession_stepOk {config} {v : Option String} {α : Type} (at_s : Int64) (n : Name) (sid : SessionId)
    (k : TxnM RookeryDb RookeryError α) (m : Moment) {db : RookeryDb} (h : Valid.Get config db)
    (hk : ∀ db₁, StepOk config n v db db₁ → (∀ r, db₁.sessions.get sid.val = some r → r.user = n.val) →
      k.wp (fun _ db₂ => StepOk config n v db₁ db₂) m db₁) :
    (withSession config at_s n sid k).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold withSession
  rw [DbM.bind_eq, DbM.wp_bind]
  refine DbM.wp_mono (sessionTxn_owner_stepOk (v := v) at_s n sid m h) fun ok db₁ ⟨h₁, hown⟩ => ?_
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte]; db_wp; exact h₁
  · simp only [↓reduceIte]
    exact DbM.wp_mono (wp_stepOk_bind (hk db₁ h₁ (hown rfl)) fun _ _ h₂ => by
      db_wp; exact stepOk_refl n h₂.1) fun _ _ h₂ => stepOk_trans h₁ h₂

private theorem logOutTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment)
    {db : RookeryDb} (h : Valid.Get config db) :
    (logOutTxn config at_s n sid).wp (fun _ db' => StepOk config n v db db') m db :=
  withSession_stepOk at_s n sid _ m h fun _ h₁ hown => close_stepOk n sid.val m h₁.1 hown

private theorem newTokenTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment)
    {db : RookeryDb} (h : Valid.Get config db) :
    (newTokenTxn config at_s n sid).wp (fun _ db' => StepOk config n v db db') m db := by
  refine withSession_stepOk at_s n sid _ m h fun db₁ h₁ _ => ?_
  db_wp
  cases hg : db₁.members.get n with
  | none => db_wp; exact stepOk_refl n h₁.1
  | some mem =>
    db_wp
    split
    · db_wp
      exact members_replace_stepOk h₁.1 { mem with token := some ((mem.token.map Generation.next).getD .first) }
        (h₁.1.2.2.2.1 n mem hg)
    · db_wp; exact stepOk_refl n h₁.1

private theorem webActTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (sid : SessionId) (op : Action)
    (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (webActTxn config at_s n sid op).wp (fun _ db' => StepOk config n v db db') m db :=
  withSession_stepOk at_s n sid _ m h fun _ h₁ _ => actTxn_stepOk at_s n op m h₁.1

private theorem apiTxn_stepOk {config} {v : Option String} (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (op : Action)
    (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    (apiTxn config at_s n token seq op).wp (fun _ db' => StepOk config n v db db') m db := by
  unfold apiTxn bearerQuery
  db_wp
  cases hg : db.members.get n with
  | none => exact stepOk_refl n h
  | some mem =>
    have hname : mem.name = n := h.2.2.2.1 n mem hg
    cases ht : mem.token == some token
    · simp only [Option.filter_some, ht, Bool.false_eq_true, ↓reduceIte]
      db_wp; exact stepOk_refl n h
    · simp only [Option.filter_some, ht, ↓reduceIte]
      split
      · db_wp; exact stepOk_refl n h
      · exact wp_stepOk_bind (apiChangeTxn_stepOk at_s n mem hname seq _ m h) fun _ _ h₂ => by
          db_wp; exact stepOk_refl n h₂.1

/-- Every command keeps `Valid`, removes no member, and changes only the rows of its account. -/
theorem cmd_stepOk {β : Type} (c : Cmd β) (m : Moment) {db : RookeryDb} (h : Valid.Get config db) :
    ((cmdHandler config).run c).wp (fun _ db' => StepOk config c.name c.op.visitor? db db') m db := by
  obtain ⟨n, op⟩ := c
  cases op
  case signUp hash kind => exact signUpTxn_stepOk n hash kind m h
  case logIn at_s visitor checked => exact logInTxn_stepOk at_s n visitor checked m h
  case logOut at_s sid => exact logOutTxn_stepOk at_s n sid m h
  case newToken at_s sid => exact newTokenTxn_stepOk at_s n sid m h
  case web at_s sid action => exact webActTxn_stepOk at_s n sid action m h
  case api at_s token seq action => exact apiTxn_stepOk at_s n token seq action m h
  -- A command that reads and writes nothing keeps every account as it found it.
  all_goals unfold cmdHandler; db_wp; exact stepOk_refl n h

end Rookery
