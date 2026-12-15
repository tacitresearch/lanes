import Lanes.Proofs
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
theorem signUp_commits (n : Name) (hash : PasswordHash) (kind : Kind) (m : Moment) {db : RookeryDb}
    (hfree : db.members.get n = none)
    (hroom : db.members.size < config.maxAccounts) :
    (signUpTxn config n hash kind).wpTotal (fun reply db' =>
      reply = .signedUp ∧
      db'.members.get n = some { name := n, hash, kind, token := none, lastSeq := ⟨0, by decide⟩ } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      { db' with members := db.members } = db) m db := by
  unfold signUpTxn
  db_wp
  simp +contextual [Subtype.ext_iff, TableMap.insert_of_get_none hfree]
  exact ⟨hfree, fun _ => Nat.lt_of_le_of_lt (TableMap.countWhere_le_size _ _) hroom⟩

/-- An open session of `n`'s is accepted, and at most its time of last use is written. -/
private theorem sessionTxn_open (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment) {db : RookeryDb}
    {r : Auth.Rows.SessionRow} (hget : db.sessions.get sid.val = some r) (hid : r.id = sid.val) (huser : r.user = n.val)
    (hlive : Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true) :
    (sessionTxn config at_s n sid).wpTotal (fun ok db₁ => ok = true ∧ (db₁ = db ∨ db₁ =
      { db with sessions := (db.sessions.update sid.val fun _ => { r with used_s := max at_s r.used_s }).2 }))
      m db := by
  unfold sessionTxn
  db_wp [hget, huser]
  refine ⟨fun _ => Auth.Rows.Sessions.wpTotal_accepts _ _ _ _ _ _ _ (by simp [hget])
    (fun r' hr' _ => ?_) (fun r' hr' hl => ?_), nofun⟩ <;>
    simp only [RookeryDb.sessionsRef_getMap, hget, Option.some.injEq] at hr' <;> subst hr'
  · simp [huser, hid]
  · simp [hlive] at hl

/-- Session `sid` is `n`'s and open at `at_s`: stored under its own id, neither idle nor too old. -/
def SessionOpen (at_s : Int64) (n : Name) (sid : SessionId) (db : RookeryDb) : Prop :=
  ∃ r, db.sessions.get sid.val = some r ∧ r.id = sid.val ∧ r.user = n.val ∧
    Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true

/-- Under an open session of `n`'s, `withSession` commits what its body commits under the same
assumption on drawn ids, on a database whose sessions differ from `db`'s at most at `sid`. -/
theorem withSession_open_under {α : Type} (fresh : Int64 → RookeryDb → Prop) (at_s : Int64)
    (n : Name) (sid : SessionId) (k : TxnM RookeryDb RookeryError α) (m : Moment) {db : RookeryDb}
    (hopen : SessionOpen config at_s n sid db) (post : Under α → RookeryDb → Prop)
    (hk : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid.val → s.get k = db.sessions.get k) →
      k.wpTotalFresh fresh (fun a db' => post (.open a) db') m { db with sessions := s }) :
    (withSession config at_s n sid k).wpTotalFresh fresh post m db := by
  obtain ⟨r, hget, hid, huser, hlive⟩ := hopen
  unfold withSession
  rw [DbM.bind_eq, DbM.wpTotalFresh_bind]
  refine DbM.wpTotalFresh_mono (DbM.wpTotalFresh_of_wpTotal
    (sessionTxn_open config at_s n sid m hget hid huser hlive)) (fun _ _ h => h) fun ok db₁ ⟨hok, hdb⟩ => ?_
  subst hok
  simp only [↓reduceIte]
  rw [DbM.bind_eq, DbM.wpTotalFresh_bind]
  rcases hdb with rfl | rfl
  · exact DbM.wpTotalFresh_mono (hk _ fun _ _ => rfl) (fun _ _ h => h) fun _ _ h => by db_wp; exact h
  · exact DbM.wpTotalFresh_mono (hk _ fun k hk => by simp [hk]) (fun _ _ h => h)
      fun _ _ h => by db_wp; exact h

/-- `withSession_open_under` for a body that commits for every drawn id. -/
private theorem withSession_open {α : Type} (at_s : Int64) (n : Name) (sid : SessionId)
    (k : TxnM RookeryDb RookeryError α) (m : Moment) {db : RookeryDb}
    (hopen : SessionOpen config at_s n sid db) (post : Under α → RookeryDb → Prop)
    (hk : ∀ s : TableMap Int64 Auth.Rows.SessionRow, (∀ k, k ≠ sid.val → s.get k = db.sessions.get k) →
      k.wpTotal (fun a db' => post (.open a) db') m { db with sessions := s }) :
    (withSession config at_s n sid k).wpTotal post m db :=
  (DbM.wpTotalFresh_true _ post m db).mp (withSession_open_under config _ at_s n sid k m hopen post
    fun s hs => DbM.wpTotalFresh_of_wpTotal (hk s hs))

/-- **Logging out of an open session commits and closes it:** its row is gone, and every other
session and table is as it was. -/
theorem logOut_commits (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment) {db : RookeryDb}
    (hopen : SessionOpen config at_s n sid db) :
    (logOutTxn config at_s n sid).wpTotal (fun reply db' =>
      reply = .open () ∧ db'.sessions.get sid.val = none ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      { db' with sessions := db.sessions } = db) m db := by
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  db_wp
  simp +contextual [hs]

/-- **A new API token for a bot with an open session commits:** the token returned is the next
generation, the stored one plus one or `1` when it has none, the bot's row holds it, and only that
row and the session's time of last use change. -/
theorem newToken_commits (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment) {db : RookeryDb}
    {mem : Member} (hopen : SessionOpen config at_s n sid db)
    (hmem : db.members.get n = some mem) (hname : mem.name = n) (hbot : mem.kind = .bot) :
    let next := (mem.token.map Generation.next).getD .first
    (newTokenTxn config at_s n sid).wpTotal (fun reply db' =>
      reply = .open (.made next) ∧
      db'.members.get n = some { mem with token := some next } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      { db' with members := db.members, sessions := db.sessions } = db) m db := by
  intro next
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  db_wp [hmem, hname, hbot]
  simp +contextual [Subtype.ext_iff, hs, hmem, next]

/-- **A person's account takes no API token:** under an open session, the request is answered
`.notBot`, and nothing but the session's time of last use changes. -/
theorem newToken_person (at_s : Int64) (n : Name) (sid : SessionId) (m : Moment) {db : RookeryDb}
    {mem : Member} (hopen : SessionOpen config at_s n sid db)
    (hmem : db.members.get n = some mem) (hperson : mem.kind = .person) :
    (newTokenTxn config at_s n sid).wpTotal (fun reply db' =>
      reply = .open .notBot ∧ { db' with sessions := db.sessions } = db) m db := by
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  db_wp [hmem, hperson]

/-- A member under the follow limit who follows another member not yet followed stores that edge. -/
private theorem followTxn_new (n whom : Name) (m : Moment) {db : RookeryDb} (hne : whom ≠ n)
    (hme : (db.members.get n).isSome = true) (hwhom : (db.members.get whom).isSome = true)
    (hnew : db.follows.get (n, whom) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (followTxn n whom).wpTotal (E := RookeryError) (fun reply db' => reply = .followed ∧ db' =
      { db with follows := db.follows.upsert (n, whom) { follower := n, followee := whom } }) m db := by
  obtain ⟨me, hme⟩ := Option.isSome_iff_exists.mp hme
  obtain ⟨target, hwhom⟩ := Option.isSome_iff_exists.mp hwhom
  unfold followTxn
  db_wp [hne, hme, hwhom, hnew]
  simp only [not_false_eq_true, true_imp_iff, false_imp_iff, true_and]
  simp [TableMap.insert_of_get_none hnew, TableMap.length_scanInOrder]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfew

/-- **A signed-in member's follow is stored:** following another member, not yet followed and
under the follow limit, commits `.followed` with the edge `(n, whom)`; only it and the session's
time of last use change. -/
theorem webAct_follow_commits (at_s : Int64) (n : Name) (sid : SessionId) (whom : Name) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) (hne : whom ≠ n)
    (hme : (db.members.get n).isSome = true) (hwhom : (db.members.get whom).isSome = true)
    (hnew : db.follows.get (n, whom) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (webActTxn config at_s n sid (.follow whom)).wpTotal (fun reply db' =>
      reply = .open .followed ∧
      db'.follows.get (n, whom) = some { follower := n, followee := whom } ∧
      (∀ k, k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      { db' with follows := db.follows, sessions := db.sessions } = db) m db := by
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  refine DbM.wpTotal_mono (followTxn_new n whom m (db := { db with sessions := s })
    hne hme hwhom hnew hfew) fun a db' ⟨ha, hdb⟩ => ?_
  subst ha hdb
  simp +contextual [hs]

/-- **A signed-in member's delete removes their post:** it commits `.deleted`, and only that post
and the session's time of last use change. -/
theorem webAct_delete_commits (at_s : Int64) (n : Name) (sid : SessionId) (postId : PostId) (m : Moment)
    {db : RookeryDb} {p : Post} (hopen : SessionOpen config at_s n sid db)
    (hpost : db.posts.get (n, postId.val) = some p) :
    (webActTxn config at_s n sid (.delete postId)).wpTotal (fun reply db' =>
      reply = .open .deleted ∧
      db'.posts.get (n, postId.val) = none ∧
      (∀ k, k ≠ (n, postId.val) → db'.posts.get k = db.posts.get k) ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      { db' with posts := db.posts, sessions := db.sessions } = db) m db := by
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  unfold actTxn deleteTxn
  db_wp
  simp +contextual [Subtype.ext_iff, hs, hpost, TableMap.contains_eq_isSome]

/-- **A signed-in member's unfollow removes the edge:** it commits `.unfollowed`, and only the edge
`(n, whom)` and the session's time of last use change. -/
theorem webAct_unfollow_commits (at_s : Int64) (n : Name) (sid : SessionId) (whom : Name) (m : Moment)
    {db : RookeryDb} (hopen : SessionOpen config at_s n sid db) :
    (webActTxn config at_s n sid (.unfollow whom)).wpTotal (fun reply db' =>
      reply = .open .unfollowed ∧
      db'.follows.get (n, whom) = none ∧
      (∀ k, k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      { db' with follows := db.follows, sessions := db.sessions } = db) m db := by
  refine withSession_open config at_s n sid _ m hopen _ fun s hs => ?_
  unfold actTxn unfollowTxn
  db_wp
  simp +contextual [hs]

/-- With `n`'s token and a `seq` above the last one, not yet recorded, `apiTxn` commits what
`actTxn` commits under the same assumption on drawn ids, then moves `lastSeq` to `seq`, drops the
last change's key, and records the reply under `keyOf n seq`. -/
theorem apiTxn_fresh_under (fresh : Int64 → RookeryDb → Prop) (at_s : Int64) (n : Name)
    (token : Generation) (seq : Seq) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token = some token) (hseq : mem.lastSeq.val < seq.val) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ApiReply → RookeryDb → Prop)
    (hact : (actTxn config at_s n op).wpTotalFresh fresh (fun a db₁ => db₁.apiKeys = db.apiKeys ∧
      post (.replied a) { db₁ with
        members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
        apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
          { key := keyOf n seq, requestHash := op.text, answer := RookeryDb.apiKeysKeys.payload.encode a,
            created_at_ms := Int64.ofNat m.now_ms } }) m db) :
    (apiTxn config at_s n token seq op).wpTotalFresh fresh post m db := by
  subst hname
  have hfilter : Option.filter (fun m : Member => m.token == some token) (some mem) = some mem := by
    simp [Option.filter, htoken]
  have hnot : ¬seq.val < mem.lastSeq.val := Int64.lt_asymm hseq
  unfold apiTxn bearerQuery
  db_wp [hmem, hfilter, hnot]
  unfold apiChangeTxn
  refine ⟨False.elim, fun _ => RookeryDb.apiKeysKeys.wpTotalFresh_once _ _ _ _ _ _ _ _ (by simpa using hkey) ?_⟩
  db_wp [hseq, RookeryDb.apiKeysKeys_ref]
  refine DbM.wpTotalFresh_mono hact (fun _ _ h => h) fun a db₁ ⟨hkeys, hpost⟩ => ?_
  simpa [hkeys, hkey] using hpost

/-- `apiTxn_fresh_under` for an action that commits for every drawn id. -/
private theorem apiTxn_fresh (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (op : Action) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token = some token) (hseq : mem.lastSeq.val < seq.val) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (post : ApiReply → RookeryDb → Prop)
    (hact : (actTxn config at_s n op).wpTotal (fun a db₁ => db₁.apiKeys = db.apiKeys ∧ post (.replied a) { db₁ with
      members := (db₁.members.update n fun _ => { mem with lastSeq := seq }).2,
      apiKeys := (db.apiKeys.deleteReturning (keyOf n mem.lastSeq)).2.upsert (keyOf n seq)
        { key := keyOf n seq, requestHash := op.text, answer := RookeryDb.apiKeysKeys.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms } }) m db) :
    (apiTxn config at_s n token seq op).wpTotal post m db :=
  (DbM.wpTotalFresh_true _ post m db).mp (apiTxn_fresh_under config _ at_s n token seq op m hmem hname
    htoken hseq hkey post (DbM.wpTotalFresh_of_wpTotal hact))

/-- **A bot's follow is stored and recorded:** with its token and a new `seq`, following another
member, not yet followed and under the follow limit, commits `.followed` with the edge `(n, whom)`,
`lastSeq` at `seq`, and the reply recorded under `keyOf n seq`. -/
theorem api_follow_commits (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (whom : Name) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token = some token) (hseq : mem.lastSeq.val < seq.val) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hne : whom ≠ n) (hwhom : (db.members.get whom).isSome = true)
    (hnew : db.follows.get (n, whom) = none)
    (hfew : db.follows.countWhere (follows.col.follower.eq n).eval < maxFollowed) :
    (apiTxn config at_s n token seq (.follow whom)).wpTotal (fun reply db' =>
      reply = .replied .followed ∧
      db'.follows.get (n, whom) = some { follower := n, followee := whom } ∧
      (∀ k, k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.follow whom).text,
          answer := RookeryDb.apiKeysKeys.payload.encode .followed, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, follows := db.follows, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n token seq _ m hmem hname htoken hseq hkey _ ?_
  refine DbM.wpTotal_mono (followTxn_new n whom m hne (by simp [hmem]) hwhom hnew hfew)
    fun a db' ⟨ha, hdb⟩ => ?_
  subst ha hdb
  simp +contextual [Subtype.ext_iff, hmem]

/-- **A bot's delete removes its post and is recorded:** with its token and a new `seq` it commits
`.deleted`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`. -/
theorem api_delete_commits (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (postId : PostId) (m : Moment)
    {db : RookeryDb} {mem : Member} {p : Post} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token = some token) (hseq : mem.lastSeq.val < seq.val) (hkey : db.apiKeys.get (keyOf n seq) = none)
    (hpost : db.posts.get (n, postId.val) = some p) :
    (apiTxn config at_s n token seq (.delete postId)).wpTotal (fun reply db' =>
      reply = .replied .deleted ∧
      db'.posts.get (n, postId.val) = none ∧
      (∀ k, k ≠ (n, postId.val) → db'.posts.get k = db.posts.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.delete postId).text,
          answer := RookeryDb.apiKeysKeys.payload.encode .deleted, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, posts := db.posts, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n token seq _ m hmem hname htoken hseq hkey _ ?_
  unfold actTxn deleteTxn
  db_wp
  simp +contextual [Subtype.ext_iff, hmem, hpost, TableMap.contains_eq_isSome]

/-- **A bot's unfollow removes the edge and is recorded:** with its token and a new `seq` it
commits `.unfollowed`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`. -/
theorem api_unfollow_commits (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (whom : Name) (m : Moment)
    {db : RookeryDb} {mem : Member} (hmem : db.members.get n = some mem) (hname : mem.name = n)
    (htoken : mem.token = some token) (hseq : mem.lastSeq.val < seq.val) (hkey : db.apiKeys.get (keyOf n seq) = none) :
    (apiTxn config at_s n token seq (.unfollow whom)).wpTotal (fun reply db' =>
      reply = .replied .unfollowed ∧
      db'.follows.get (n, whom) = none ∧
      (∀ k, k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
      db'.members.get n = some { mem with lastSeq := seq } ∧
      (∀ k, k ≠ n → db'.members.get k = db.members.get k) ∧
      db'.apiKeys.get (keyOf n seq) = some
        { key := keyOf n seq, requestHash := (Action.unfollow whom).text,
          answer := RookeryDb.apiKeysKeys.payload.encode .unfollowed, created_at_ms := Int64.ofNat m.now_ms } ∧
      (∀ k, k ≠ keyOf n seq → k ≠ keyOf n mem.lastSeq → db'.apiKeys.get k = db.apiKeys.get k) ∧
      { db' with members := db.members, follows := db.follows, apiKeys := db.apiKeys } = db) m db := by
  refine apiTxn_fresh config at_s n token seq _ m hmem hname htoken hseq hkey _ ?_
  unfold actTxn unfollowTxn
  db_wp
  simp +contextual [Subtype.ext_iff, hmem]

end Rookery
