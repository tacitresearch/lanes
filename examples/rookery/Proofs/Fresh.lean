import Proofs.Commits

/-! What a command of rookery's that draws an id commits, on any database (`DbM.wpTotalFresh`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-! ## What a command that draws an id commits, on any database

`DbM.wpTotalFresh`: under the hypotheses the command commits, for every clock and every drawn id
that no stored row of its kind holds, with the result and rows stated. A drawn id that a stored row
holds aborts `.idCollision`, so `DbM.wpTotal`, which is for every id, holds of none of these on a
database with such rows; that the store draws no such id is assumed, not proved (`TRUST.md`). -/

/-- The rate-limit window a post by `n` at `at_s` counts in, as `postTxn` reads it: its start and
the posts counted so far. A window that has run out, or none stored, starts a new one at `at_s`. -/
def windowAt (at_s : Int64) (n : String) (db : RookeryDb) : Int64 × Nat :=
  let w := (db.windows.get n).getD { name := n, start_s := at_s, count := 0 }
  if w.start_s.toInt + config.window_s ≤ at_s.toInt then (at_s, 0) else (w.start_s, w.count.toInt.toNat)

/-- `n`'s rate-limit window once a post at `at_s` is counted in it. -/
def windowAfter (at_s : Int64) (n : String) (db : RookeryDb) : Window :=
  { name := n, start_s := (windowAt config at_s n db).1,
    count := Int64.ofNat ((windowAt config at_s n db).2 + 1) }

/-- A member under the rate limit who posts under an id none of `n`'s posts holds stores the post
and counts it in the window. -/
private theorem postTxn_commits (at_s : Int64) (n body : String) (m : Moment) {db : RookeryDb}
    (hme : (db.members.get n).isSome = true)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (postTxn config at_s n body).wpTotalFresh (fun id d => d.posts.get (n, id) = none)
      (fun reply db' => ∃ id, reply = .posted id ∧ db.posts.get (n, id) = none ∧ db' =
        { db with posts := db.posts.upsert (n, id) { author := n, id, body, posted_s := at_s },
                  windows := db.windows.upsert n (windowAfter config at_s n db) }) m db := by
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp hme
  unfold postTxn
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.windowsRef_getMap, RookeryDb.windowsRef_setMap,
    RookeryDb.postsRef_getMap, RookeryDb.postsRef_setMap, posts_keyOf, windows_keyOf, hme]
  refine ⟨(fun hc => nomatch hc), fun _ => ⟨fun hc => absurd hc (Nat.not_le.mpr hunder),
    fun _ id hfree => ?_⟩⟩
  have hc : db.posts.contains (n, id) = false := by simpa [TableMap.contains_eq_isSome] using hfree
  simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, false_imp_iff,
    and_true, true_imp_iff]
  exact ⟨id, rfl, hfree, rfl⟩

/-- **A signed-in member's post under the rate limit is stored under their account.** On any
database where `n` has an open session and fewer than `maxPerWindow` posts counted in the window
`windowAt` reads, the action commits `.posted id` for every drawn id none of `n`'s posts holds
(`DbM.wpTotalFresh`), with the post under `(n, id)` and the window counting it (`windowAfter`); only
those two rows and the session's time of last use change. -/
theorem webAct_post_commits (at_s : Int64) (n : String) (sid : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (hme : (db.members.get n).isSome = true)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (webActTxn config at_s n sid (.post body)).wpTotalFresh (fun id d => d.posts.get (n, id) = none)
      (fun reply db' => ∃ id,
        reply = some (.posted id) ∧
        db.posts.get (n, id) = none ∧
        db'.posts.get (n, id) = some { author := n, id, body := body.val, posted_s := at_s } ∧
        (∀ k, k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
        db'.windows.get n = some (windowAfter config at_s n db) ∧
        (∀ k, k ≠ n → db'.windows.get k = db.windows.get k) ∧
        (∀ k, k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
        { db' with posts := db.posts, windows := db.windows, sessions := db.sessions } = db) m db := by
  refine webActTxn_open_under config _ at_s n sid _ m hopen _ fun s hs => ?_
  refine DbM.wpTotalFresh_mono (postTxn_commits config at_s n body.val m (db := { db with sessions := s })
    hme hunder) (fun _ _ h => h) fun a db' ⟨id, ha, hfree, hdb⟩ => ⟨id, ?_⟩
  subst ha hdb
  simp +contextual [hs, hfree, windowAfter, windowAt]

/-- **A bot's post under the rate limit is stored and recorded.** On any database where `n` holds
the token, `seq` is new and fewer than `maxPerWindow` posts are counted in the window `windowAt`
reads, the call commits `.posted id` for every drawn id none of `n`'s posts holds
(`DbM.wpTotalFresh`), with the post under `(n, id)`, the window counting it (`windowAfter`),
`lastSeq` at `seq` and the reply recorded under `keyOf n seq`. -/
theorem api_post_commits (at_s : Int64) (n : String) (seq : Int64) (body : Body) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hunder : (windowAt config at_s n db).2 < config.maxPerWindow.toInt.toNat) :
    (apiTxn config at_s n mem.token seq (.post body)).wpTotalFresh
      (fun id d => d.posts.get (n, id) = none) (fun reply db' => ∃ id,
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
                   apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh_under config _ at_s n seq _ m hmem hname htoken hseq hkey _ ?_
  refine DbM.wpTotalFresh_mono (postTxn_commits config at_s n body.val m (by simp [hmem]) hunder)
    (fun _ _ h => h) fun a db' ⟨id, ha, hfree, hdb⟩ => ?_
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

/-- Closing sessions never aborts and draws no id: it leaves `closeAll` of them. -/
private theorem closeAll_commits (fresh : Int64 → RookeryDb → Prop) (ss : List Auth.Rows.SessionRow)
    (post : Unit → RookeryDb → Prop) (m : Moment) (db : RookeryDb)
    (h : post () { db with sessions := closeAll ss db.sessions }) :
    (ss.forM fun s => Auth.Rows.Sessions.close (E := RookeryError) RookeryDb.sessionsRef s.id).wpTotalFresh
      fresh post m db := by
  induction ss generalizing db with
  | nil => exact h
  | cons s rest ih =>
    change (DbM.bind (Auth.Rows.Sessions.close RookeryDb.sessionsRef s.id) fun _ => rest.forM _).wpTotalFresh
      _ _ m db
    unfold Auth.Rows.Sessions.close
    db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap]
    exact ih _ h

/-- Opening a session on any database, under an id no stored session holds: the session is stored
under it and then the sessions `closed` are closed. Each of those is one of `n`'s, and there is
none when `n` held fewer than `maxSessions`. -/
private theorem openSessionTxn_commits (at_s : Int64) (n : String) (m : Moment) {db : RookeryDb} :
    (openSessionTxn config at_s n).wpTotalFresh (fun id d => d.sessions.get id = none)
      (fun sid db' => db.sessions.get sid = none ∧
        ∃ closed : List Auth.Rows.SessionRow,
          (∀ s ∈ closed, s.user = n ∧ ∃ k, (db.sessions.upsert sid
            { id := sid, user := n, started_s := at_s, used_s := at_s }).get k = some s) ∧
          (db.sessions.countWhere (fun s => s.user == n) < config.maxSessions → closed = []) ∧
          db' = { db with sessions := closeAll closed (db.sessions.upsert sid
            { id := sid, user := n, started_s := at_s, used_s := at_s }) }) m db := by
  unfold openSessionTxn Auth.Rows.Sessions.create Auth.Rows.Sessions.ofUser
  db_wp [RookeryDb.sessionsRef_getMap, RookeryDb.sessionsRef_setMap, sessions_keyOf]
  intro id hnone
  have hfree : db.sessions.contains id = false := by simpa [TableMap.contains_eq_isSome] using hnone
  have hins : ∀ row, db.sessions.insert id row = (true, db.sessions.upsert id row) := fun _ => by
    simp [TableMap.insert, hfree]
  simp only [hins, Bool.not_true, Bool.false_eq_true, false_imp_iff, not_false_eq_true, true_imp_iff,
    true_and]
  refine closeAll_commits _ _ _ m _ ⟨hnone, _, fun s hs => ?_, fun hroom => ?_, rfl⟩
  · obtain ⟨hk, huser⟩ := TableMap.mem_scanInOrder (List.mem_mergeSort.mp (List.mem_of_mem_take hs))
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

/-- What `openSessionTxn_commits` leaves of the sessions: none but the stored ones and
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

/-- **A right password at an unlocked account logs in.** On any database whose sessions are stored
under their own ids (`SessionsKeyed`, part of `Valid`), for a member whose stored hash is the one
checked and who is not locked out at `at_s`, the log-in commits `.loggedIn sid at_s` for every drawn
id no stored session holds (`DbM.wpTotalFresh`), with the member's hash replaced by `rehash` if
there is one and only `n`'s member and failure rows and the sessions written. Of the sessions: none
appears but the new one, and no other account's is closed. While `n` holds fewer than
`maxSessions`, the new session is stored and every other is as it was. At the limit the log-in also
closes sessions of `n`'s, oldest by start and then id, and which is **not pinned down**: nothing
here says the new session is not among them, as it is when `maxSessions = 0` or when `n`'s other
sessions all began later (a clock set back) or in the same second under greater ids. -/
theorem logIn_commits (at_s : Int64) (n : String) (rehash : Option String) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (hunlocked : ∀ r, db.failures.get n = some r → Auth.Rows.Failures.isLocked config.failures r at_s = false)
    (hkeyed : SessionsKeyed db) :
    (logInTxn config at_s n (.right mem.hash rehash)).wpTotalFresh (fun id d => d.sessions.get id = none)
      (fun res db' =>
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
    refine DbM.wpTotalFresh_mono (openSessionTxn_commits config at_s _ m) (fun _ _ h => h)
      (fun sid db' ⟨hfree, closed, hclosed, hroom, hdb⟩ => ?_) <;>
    subst hdb <;>
    obtain ⟨h1, h2, h3⟩ := sessions_after_open (db := db) (n := mem.name) (limit := config.maxSessions)
      (row := { id := sid, user := mem.name, started_s := at_s, used_s := at_s })
      hkeyed ⟨rfl, rfl⟩ hfree hclosed hroom <;>
    exact ⟨sid, rfl, hfree, h1, h2, h3, by simp +contextual [hmem]⟩

end Rookery
