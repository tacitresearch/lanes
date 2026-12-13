import Proofs.Invariants

/-! What each of rookery's commands commits, under stated preconditions (`DbM.wpTotal`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-! ## What each command commits

`DbM.wpTotal`: under the hypotheses the command commits, for every clock and every drawn id, with
the result and rows stated. The last conjunct of each says which tables changed at all. The three
commands that draw an id, a log-in and a post from the browser or the API, are below, under
`DbM.wpTotalFresh`. -/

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
  simp [hnew, TableMap.insert, TableMap.contains, TableMap.scanInOrder, TableMap.filter]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfew

/-- With an open session of `n`'s, `webActTxn` commits what `actTxn` commits under the same
assumption on drawn ids, on a database whose sessions differ from `db`'s at most at `sid`. -/
theorem webActTxn_open_under (fresh : Int64 → RookeryDb → Prop) (at_s : Int64) (n : String)
    (sid : Int64) (op : Action) (m : Moment) {db : RookeryDb} (hopen : SessionOpen config at_s n sid db)
    (post : Option ActReply → RookeryDb → Prop)
    (hact : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid → s.get k = db.sessions.get k) →
      (actTxn config at_s n op).wpTotalFresh fresh (fun a db' => post (some a) db') m
        { db with sessions := s }) :
    (webActTxn config at_s n sid op).wpTotalFresh fresh post m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold webActTxn
  rw [DbM.bind_eq, DbM.wpTotalFresh_bind]
  refine DbM.wpTotalFresh_mono (DbM.wpTotalFresh_of_wpTotal
    (sessionTxn_open config at_s n sid m hget hid huser hlive)) (fun _ _ h => h) fun ok db₁ ⟨hok, hdb⟩ => ?_
  subst hok
  simp only [↓reduceIte]
  db_wp
  rcases hdb with rfl | rfl
  · exact hact _ fun _ _ => rfl
  · exact hact _ fun k hk => by simp [hk]

/-- `webActTxn_open_under` for an action that commits for every drawn id. -/
private theorem webActTxn_open (at_s : Int64) (n : String) (sid : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (post : Option ActReply → RookeryDb → Prop)
    (hact : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid → s.get k = db.sessions.get k) →
      (actTxn config at_s n op).wpTotal (fun a db' => post (some a) db') m { db with sessions := s }) :
    (webActTxn config at_s n sid op).wpTotal post m db :=
  (DbM.wpTotalFresh_true _ post m db).mp (webActTxn_open_under config _ at_s n sid op m hopen post
    fun s hs => DbM.wpTotalFresh_of_wpTotal (hact s hs))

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
`actTxn` commits under the same assumption on drawn ids, then moves `lastSeq` to `seq`, drops the
last change's key, and records the reply under `keyOf n seq`. -/
theorem apiTxn_fresh_under (fresh : Int64 → RookeryDb → Prop) (at_s : Int64) (n : String)
    (seq : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ActReply → RookeryDb → Prop)
    (hact : (actTxn config at_s n op).wpTotalFresh fresh (fun a db₁ => db₁.apiKeys = db.apiKeys ∧
      post a { db₁ with
        members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
        apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
          { key := keyOf n seq, requestHash := op.text, answer := apiKeysCodec.payload.encode a,
            created_at_ms := Int64.ofNat m.now_ms } }) m db) :
    (apiTxn config at_s n mem.token seq op).wpTotalFresh fresh post m db := by
  subst hname
  have hfilter : Option.filter (fun m : Member => decide (m.token ≠ 0 ∧ mem.token = m.token)) (some mem) =
      some mem := by simp [Option.filter, htoken]
  have hnot : ¬seq < mem.lastSeq := Int64.lt_asymm hseq
  unfold apiTxn bearerQuery apiChangeTxn IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record
  db_wp [RookeryDb.membersRef_getMap, RookeryDb.membersRef_setMap, RookeryDb.apiKeysRef_getMap,
    RookeryDb.apiKeysRef_setMap, members_keyOf, apiKeysCodec_ref, hmem, hkey, hfilter, hnot, hseq]
  refine ⟨id, fun _ => DbM.wpTotalFresh_mono hact (fun _ _ h => h) fun a db₁ ⟨hkeys, hpost⟩ => ?_⟩
  have hkeyOf : ∀ e : IdempotencyKeys.Entry, RookeryDb.apiKeysCodec.keyOf e = e.key := fun _ => rfl
  simp [hkeyOf, hkeys, TableMap.insert, TableMap.contains, hkey, hpost]

/-- `apiTxn_fresh_under` for an action that commits for every drawn id. -/
private theorem apiTxn_fresh (at_s : Int64) (n : String) (seq : Int64) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token ≠ 0) (hseq : mem.lastSeq < seq) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ActReply → RookeryDb → Prop)
    (hact : (actTxn config at_s n op).wpTotal (fun a db₁ => db₁.apiKeys = db.apiKeys ∧ post a { db₁ with
      members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
      apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
        { key := keyOf n seq, requestHash := op.text, answer := apiKeysCodec.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms } }) m db) :
    (apiTxn config at_s n mem.token seq op).wpTotal post m db :=
  (DbM.wpTotalFresh_true _ post m db).mp (apiTxn_fresh_under config _ at_s n seq op m hmem hname
    htoken hseq hkey post (DbM.wpTotalFresh_of_wpTotal hact))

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

end Rookery
