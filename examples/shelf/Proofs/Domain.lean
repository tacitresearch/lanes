import Lanes.Proofs
import Shelf.Model
import Proofs.Invariants

/-!
The shelf's commands: each changes only the uploads of the member it is made as, keeps an id one
member's (`OneOwner`) over SQL and through the router, and stores and answers what it says.
Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- **A command changes only its own member's uploads.** Any `DbM` transaction of a command
leaves every upload of a member it is not made as (`ShelfCmd.MadeAs`) as it was; the sign-in's,
made as no one, leaves every upload as it was. -/
theorem commands_isolated (config : Config) {R : Type} (cmd : ShelfCmd R) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : ShelfDb} {a : R} {i' : Nat}
    (h : ((cmdHandler config).run cmd).run m ids i db = .ok (a, db', i'))
    (k : Member × FileId) (other : ¬ cmd.MadeAs k.1) :
    db'.uploads.get k = db.uploads.get k := by
  have hwp : ((cmdHandler config).run cmd).wp (fun _ d => d.uploads.get k = db.uploads.get k)
      m db := by
    cases cmd
    case begin who =>
      unfold cmdHandler begin count pendingCount
      db_wp
      intro _ _ id _
      have hne : k ≠ (who, ⟨id⟩) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [beq_eq_false_iff_ne.mpr hne]
    case seen who file head =>
      cases head with
      | missing => unfold cmdHandler seen; db_wp
      | stored bytes =>
        unfold cmdHandler seen
        db_wp
        have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
        split
        · trivial
        · split
          · simp [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hne]
          · trivial
    case delete who file =>
      unfold cmdHandler delete
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [beq_eq_false_iff_ne.mpr hne]
    case openSession who at_s =>
      unfold cmdHandler openSession
      db_wp
      intro id; split <;> simp
    case closeSession sid =>
      unfold cmdHandler closeSession
      db_wp
    case claimOAuthState state expires_ms =>
      unfold cmdHandler
      db_wp
  exact DbM.wp_sound _ _ _ _ hwp ids i a db' i' h

/-! ## What each request stores and answers -/

/-- **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits,
answers `full`, and leaves the database as it was. -/
theorem begin_full (maxFiles pendingMax : MaxFiles) (who : Member) {m : Moment} {db : ShelfDb}
    (hfull : maxFiles ≤ db.uploads.size) :
    (begin maxFiles pendingMax who).wpTotal (fun a db' => a = .full ∧ db' = db) m db := by
  unfold begin count pendingCount
  db_wp
  exact fun h => absurd (by simpa [WhereClause.true__eval_fun, TableMap.countWhere_true] using hfull) h

/-- **A member at `pendingMax` pending uploads cannot begin another.** With room on the shelf and
at least `pendingMax` pending uploads of `who`, a `begin` commits, answers `tooManyPending`, and
leaves the database as it was. -/
theorem begin_tooManyPending (maxFiles pendingMax : MaxFiles) (who : Member) {m : Moment}
    {db : ShelfDb} (hroom : db.uploads.size < maxFiles)
    (hpending : pendingMax ≤ db.uploads.countWhere (pendingOf who).eval) :
    (begin maxFiles pendingMax who).wpTotal (fun a db' => a = .tooManyPending ∧ db' = db) m db := by
  unfold begin count pendingCount
  db_wp
  refine ⟨fun h => absurd hroom
      (Nat.not_lt.mpr (by simpa [WhereClause.true__eval_fun, TableMap.countWhere_true] using h)),
    fun _ h => absurd hpending h⟩

/-- **An upload begun is stored pending, under an id no upload holds.** Below `maxFiles` and below
`pendingMax` pending uploads of `who`, a `begin` either commits, answers the form of the id drawn,
which no upload of any member had, so that the file it names in the store (`Web.objectKey`) is no
other upload's, and stores that upload pending, leaving every other upload and the sign-in states as
they were; or it aborts because the id drawn is taken. -/
theorem begin_stores (maxFiles pendingMax : MaxFiles) (who : Member) {m : Moment} {db : ShelfDb}
    (hroom : db.uploads.size < maxFiles)
    (hpending : db.uploads.countWhere (pendingOf who).eval < pendingMax) :
    (begin maxFiles pendingMax who).wpResult (fun a db' =>
      ∃ id, a = .form id ∧ (∀ k u, db.uploads.get k = some u → u.id ≠ id) ∧
        db'.uploads.get (who, id) =
          some { owner := who, id, state := .pending, begun_ms := Int64.ofNat m.now_ms } ∧
        (∀ k, k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
        db'.oauthStates = db.oauthStates)
      (fun e => e = .idTaken) m db := by
  unfold begin count pendingCount
  db_wp
  refine ⟨fun h => absurd hroom
      (Nat.not_lt.mpr (by simpa [WhereClause.true__eval_fun, TableMap.countWhere_true] using h)),
    fun _ => ⟨fun h => absurd hpending (Nat.not_lt.mpr h), fun _ id => ?_⟩⟩
  by_cases hx : db.uploads.existsWhere (uploads.col.id.eq ⟨id⟩).eval = true
  · simp [hx]
  · have hfree : ∀ k u, db.uploads.get k = some u → u.id ≠ ⟨id⟩ := fun k u hk hid =>
      hx ((TableMap.existsWhere_iff _ _).mpr ⟨k, u, hk, by show (u.id == ⟨id⟩) = true; simp [hid]⟩)
    simp only [hx, Bool.false_eq_true]
    refine fun _ => ⟨⟨id⟩, rfl, hfree, by simp [TableMap.get_upsert], fun k hk => ?_⟩
    simp [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hk]

/-- **A file the store holds is listed with its size.** When the member's upload is stored
under its own key, a `seen` with the size the store gave commits, answers `listed`, and stores
that size on the upload, leaving every other upload and the sign-in states as they were. -/
theorem seen_lists (who : Member) (file : FileId) (bytes : Bytes) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u)
    (hkey : (u.owner, u.id) = (who, file)) :
    (seen who file (.stored bytes)).wpTotal (fun a db' =>
      a = .listed ∧
      db'.uploads.get (who, file) = some { u with state := .stored bytes } ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates) m db := by
  obtain ⟨owner, id, state, begun_ms⟩ := u
  simp only [Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl⟩ := hkey
  unfold seen
  db_wp
  simp_all [TableMap.get_upsert]

/-- **A file the store does not hold is not listed.** A `seen` the store answered `missing`
commits, answers `notSeen`, and leaves the database as it was. -/
theorem seen_missing (who : Member) (file : FileId) {m : Moment} {db : ShelfDb} :
    (seen who file .missing).wpTotal (fun a db' => a = .notSeen ∧ db' = db) m db := by
  unfold seen
  db_wp

/-- **An upload the member did not begin is not listed.** A `seen` of an id the member has no
upload under commits, answers `notSeen`, and leaves the database as it was. -/
theorem seen_unknown (who : Member) (file : FileId) (head : Head)
    {m : Moment} {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (seen who file head).wpTotal (fun a db' => a = .notSeen ∧ db' = db) m db := by
  cases head
  · unfold seen
    db_wp
    simp [hget]
  · exact seen_missing who file

/-- **A member's upload is taken off the shelf.** A `delete` of an upload the member has
commits, answers `deleted`, and removes it, leaving every other upload and the sign-in states
as they were. -/
theorem delete_removes (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u) :
    (delete who file).wpTotal (fun a db' =>
      a = .deleted ∧ db'.uploads.get (who, file) = none ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates) m db := by
  unfold delete
  db_wp
  simp_all [TableMap.contains_eq_isSome]

/-- **An upload that is not the member's is refused.** A `delete` of an id the member has no
upload under commits and answers `refused`, with every upload as it was. -/
theorem delete_refused (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (delete who file).wpTotal (fun a db' =>
      a = .refused ∧ ∀ k, db'.uploads.get k = db.uploads.get k) m db := by
  unfold delete
  db_wp
  simp_all [TableMap.contains_eq_isSome]

/-- **The shelf lists only files the store holds, and the member's own.** Every upload on the
shelf a member sees is stored, or is the member's. -/
theorem listed_stored (who : Member) (m : Moment) (db : ShelfDb) :
    (listed who).wpTotal (fun files db' =>
      (∀ u ∈ files, (∃ bytes, u.state = .stored bytes) ∨ u.owner = who) ∧ db' = db) m db := by
  unfold listed onShelf
  db_wp
  intro u hu
  have := (List.mem_filter.mp hu).2
  cases hs : u.state with
  | stored bytes => exact .inl ⟨bytes, rfl⟩
  | pending => exact .inr (by simpa [hs] using this)

/-- **A sign-in state is claimed once.** On any database, claiming a state that is stored
commits, answers `false`, and leaves the database as it was; claiming one that is not answers
`true` and stores it, leaving the uploads as they were. -/
theorem claimOAuthState_once (config : Config) (state : String) (expires_ms : Int64) {m : Moment}
    {db : ShelfDb} :
    ((cmdHandler config).run (.claimOAuthState state expires_ms)).wpTotal (fun ok db' =>
      if db.oauthStates.contains state then ok = false ∧ db' = db
      else ok = true ∧ db'.oauthStates.get state = some { state, expires_ms } ∧
        db'.uploads = db.uploads) m db := by
  unfold cmdHandler
  db_wp
  by_cases hc : db.oauthStates.contains state = true <;>
    simp [hc, TableMap.insert_eq]

/-- **A claimed state is refused on every later claim**: the library's
`Auth.Rows.OAuthStates.claim_once` on the shelf's table. A claim that answers `true` found the
state unclaimed and stored it, and any claim of it after that answers `false` and changes nothing. -/
theorem claimOAuthState_replay (config : Config) (state : String) (expires_ms expires_ms' : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShelfDb}
    (h : ((cmdHandler config).run (.claimOAuthState state expires_ms)).run m ids i db =
      .ok (true, db', i')) :
    db.oauthStates.contains state = false ∧
    db'.oauthStates.get state = some { state, expires_ms } ∧
    ((cmdHandler config).run (.claimOAuthState state expires_ms')).run m' ids' i₂ db' =
      .ok (false, db', i₂) :=
  Auth.Rows.OAuthStates.claim_once ShelfDb.oauthStatesRef (fun _ => rfl) state expires_ms expires_ms'
    m m' ids ids' i i' i₂ h

/-! ## Who is a member -/

/-- **Who is a member**: an identity whose provider verified its email address, which an entry of
`members` admits (`Admit.admits`), and no other. -/
theorem admits_iff (members : List Admit) (who : OAuth.Identity) :
    admits members who = true ↔ who.emailVerified = true ∧
      ∃ email, who.email = some email ∧ ∃ a ∈ members, a.admits who email = true := by
  unfold admits
  cases who.email <;> simp

/-- **A domain entry trusts only the domain's own accounts**: it admits an address only at that
domain, and only from an account its provider says the domain administers (`hostedDomain`), so a
personal account that kept a verified work address is not admitted, nor is any account of a
provider that attests no domain. -/
theorem domain_needs_attestation (domain : String) (who : OAuth.Identity) (email : String)
    (h : (Admit.domain domain).admits who email = true) :
    who.hostedDomain.map (·.toLower) = some domain ∧ atDomain email domain = true := by
  simp only [Admit.admits, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.2, h.1⟩

/-- **With no entry, no one is a member**: the shelf `setup` reads with `SHELF_MEMBERS` unset lets
no one in. -/
theorem admits_nil (who : OAuth.Identity) : admits [] who = false := by
  unfold admits
  cases who.email <;> simp

/-! ## An id is one member's, the shelf holds at most `maxFiles`, and each member at most `pendingMax` pending -/

private theorem oneOwner_sub {db : ShelfDb} (h : OneOwner db) (m : TableMap (Member × FileId) Upload)
    (hsub : ∀ kv ∈ m.entries, kv ∈ db.uploads.entries) : OneOwner { db with uploads := m } :=
  fun x hx y hy => h x (hsub x hx) y (hsub y hy)

/-- Storing `r` under `k` keeps an id one member's when every upload of `r`'s id is `r`'s member's. -/
private theorem oneOwner_upsert {db : ShelfDb} (h : OneOwner db) (k : Member × FileId) (r : Upload)
    (hr : ∀ kv ∈ db.uploads.entries, kv.2.id = r.id → kv.2.owner = r.owner) :
    OneOwner { db with uploads := db.uploads.upsert k r } := by
  have hold : ∀ z ∈ (db.uploads.delete k).entries, z ∈ db.uploads.entries :=
    fun z hz => (List.mem_filter.mp hz).1
  have hd := oneOwner_sub h _ hold
  intro x hx y hy
  simp only [TableMap.entries_upsert, List.mem_cons] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact fun _ => rfl
  · exact hr y (hold y hy)
  · exact fun hid => (hr x (hold x hx) hid.symm).symm
  · exact hd x hx y hy

private theorem bounded_le {config : Config} {db : ShelfDb} (h : Bounded config db)
    (m : TableMap (Member × FileId) Upload) (hle : m.size ≤ db.uploads.size) :
    Bounded config { db with uploads := m } :=
  Nat.le_trans hle h

private theorem size_filter_le (m : TableMap (Member × FileId) Upload) (p : _ → Bool) (h) :
    (⟨m.entries.filter p, h⟩ : TableMap (Member × FileId) Upload).size ≤ m.size :=
  List.length_filter_le _ _

/-- **Every member holds at most `pendingMax` pending uploads**: `PendingBounded` says it for
every upload's owner, which covers every member since one with no upload holds `0`. -/
theorem PendingBounded.of_member {config : Config} {db : ShelfDb}
    (h : PendingBounded config db) (m : Member) :
    db.uploads.countWhere (pendingOf m).eval ≤ config.pendingMax.val := by
  cases hc : db.uploads.countWhere (pendingOf m).eval with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hpos : 0 < (db.uploads.filter (pendingOf m).eval).length := by
      rw [← TableMap.countWhere_eq_length_filter, hc]
      exact Nat.succ_pos n
    obtain ⟨u, hmem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    obtain ⟨⟨k, hget⟩, hpred⟩ := TableMap.mem_filter.mp hmem
    have howner : u.owner = m := by
      have hp := (Bool.and_eq_true _ _).mp (by simpa [pendingOf, WhereClause.and_eval] using hpred)
      exact beq_iff_eq.mp hp.1
    rw [← hc, ← howner]
    exact h (k, u) ((TableMap.get_some_iff_mem _ _ _).mp hget)

private theorem pendingBounded_le {config : Config} {db : ShelfDb} (h : PendingBounded config db)
    (t : TableMap (Member × FileId) Upload)
    (hle : ∀ m, t.countWhere (pendingOf m).eval ≤ db.uploads.countWhere (pendingOf m).eval) :
    PendingBounded config { db with uploads := t } :=
  fun kv _ => Nat.le_trans (hle kv.2.owner) (h.of_member kv.2.owner)

/-- **Every command keeps an id one member's, the shelf at most `maxFiles` uploads, and each
member at most `pendingMax` pending uploads.** -/
theorem cmd_preserves (config : Config) :
    CmdPreserves (cmdHandler config).run (ShelfInv config) := by
  intro _ cmd m db ⟨hone, hbound, hpend⟩
  cases cmd
  case begin who =>
    unfold cmdHandler begin count pendingCount
    db_wp
    refine ⟨fun _ => ⟨hone, hbound, hpend⟩, fun hroom => ⟨fun _ => ⟨hone, hbound, hpend⟩,
      fun hpendRoom id hfree => ⟨?_, ?_, ?_⟩⟩⟩
    · refine oneOwner_upsert hone _ _ fun kv hkv hid => absurd ?_ hfree
      exact (TableMap.existsWhere_iff _ _).mpr ⟨kv.1, kv.2,
        (TableMap.get_some_iff_mem _ _ _).mpr hkv, by show (kv.2.id == ⟨id⟩) = true; simp [hid]⟩
    · have hup := TableMap.countWhere_upsert_le db.uploads (who, ⟨id⟩)
        { owner := who, id := ⟨id⟩, state := .pending, begun_ms := Int64.ofNat m.now_ms } (fun _ => true)
      simp only [TableMap.countWhere_true, ↓reduceIte] at hup
      have hlt : db.uploads.size < config.maxFiles := by
        simpa [WhereClause.true__eval_fun, TableMap.countWhere_true] using Nat.lt_of_not_le hroom
      exact Nat.le_trans hup hlt
    · intro kv _
      let r : Upload :=
        { owner := who, id := ⟨id⟩, state := .pending, begun_ms := Int64.ofNat m.now_ms }
      have hup := TableMap.countWhere_upsert_le db.uploads (who, ⟨id⟩) r (pendingOf kv.2.owner).eval
      by_cases heq : kv.2.owner = who
      · rw [heq] at hup ⊢
        have hlt : db.uploads.countWhere (pendingOf who).eval < config.pendingMax.val :=
          Nat.lt_of_not_le hpendRoom
        dsimp only [r] at hup ⊢
        split at hup <;> omega
      · have hne : (pendingOf kv.2.owner).eval r = false := by
          have : (who == kv.2.owner) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
          show ((who == kv.2.owner) && pending.eval r) = false
          simp [this]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hup
        exact Nat.le_trans hup (hpend.of_member kv.2.owner)
  case seen who file head =>
    cases head with
    | missing => unfold cmdHandler seen; db_wp; exact ⟨hone, hbound, hpend⟩
    | stored bytes =>
      unfold cmdHandler seen
      db_wp
      split
      · exact ⟨nofun, fun _ => ⟨hone, hbound, hpend⟩⟩
      · rename_i v hv
        split
        · have hle := TableMap.countWhere_update_le db.uploads (who, file)
            (fun _ => { v with state := .stored bytes }) (fun _ => true) (fun _ _ => rfl)
          simp only [TableMap.update_of_get_some hv, TableMap.countWhere_true] at hle ⊢
          have h := oneOwner_upsert hone (who, file) { v with state := .stored bytes } fun kv hkv hid =>
            hone ((who, file), v) ((TableMap.get_some_iff_mem _ _ _).mp hv) kv hkv hid
          have hple : ∀ mm, (db.uploads.upsert (who, file) { v with state := .stored bytes }).countWhere
              (pendingOf mm).eval ≤ db.uploads.countWhere (pendingOf mm).eval := fun mm => by
            have hu := TableMap.countWhere_update_le db.uploads (who, file)
              (fun _ => { v with state := .stored bytes }) (pendingOf mm).eval fun _ hp => by
                have : ((v.owner == mm) && (UploadState.bytes? (.stored bytes)).isNone) = true := hp
                simp [UploadState.bytes?] at this
            simpa [TableMap.update_of_get_some hv] using hu
          exact ⟨fun _ => ⟨h, bounded_le hbound _ hle, pendingBounded_le hpend _ hple⟩,
            fun _ => ⟨h, bounded_le hbound _ hle, pendingBounded_le hpend _ hple⟩⟩
        · exact ⟨nofun, fun _ => ⟨hone, hbound, hpend⟩⟩
  case delete who file =>
    unfold cmdHandler delete
    db_wp
    have h : ShelfInv config { db with uploads := db.uploads.delete (who, file) } :=
      ⟨oneOwner_sub hone _ fun _ hz => (List.mem_filter.mp hz).1,
        bounded_le hbound _ (size_filter_le _ _ _),
        pendingBounded_le hpend _ fun mm => TableMap.countWhere_delete_le _ _ _⟩
    exact ⟨fun _ => h, fun _ => h⟩
  case openSession who at_s =>
    unfold cmdHandler openSession
    db_wp
    intro id; split
    · exact ⟨hone, hbound, hpend⟩
    · trivial
  case closeSession sid =>
    unfold cmdHandler closeSession
    db_wp
    exact ⟨hone, hbound, hpend⟩
  case claimOAuthState state expires_ms =>
    unfold cmdHandler
    db_wp
    exact ⟨hone, hbound, hpend⟩

/-! ## Sessions -/

/-- **Opening a session commits and stores a live row under every fresh id.** For every drawn id
not already held in `db.sessions`, `openSession` commits (`DbM.wpTotalFresh`), storing a live
session row for `who` at `at_s` and leaving `uploads` and `oauthStates` unchanged. -/
theorem openSession_stores (who : Member) (at_s : Int64) {m : Moment} {db : ShelfDb} :
    (openSession who at_s).wpTotalFresh (fun id d => d.sessions.get id = none)
      (fun sid db' =>
        db.sessions.get sid.val = none ∧
        db'.sessions.get sid.val =
          some { id := sid.val, user := who.key, started_s := at_s, used_s := at_s } ∧
        (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
        db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates) m db := by
  unfold openSession
  rw [DbM.bind_eq, DbM.wpTotalFresh_bind, Auth.Rows.Sessions.wpTotalFresh_createFresh]
  intro id hfresh
  have hcl : ShelfDb.sessionsRef.clashes db.sessions
      { id := id, user := who.key, started_s := at_s, used_s := at_s } = false := rfl
  have hkey : ShelfDb.sessionsCodec.keyOf
      { id := id, user := who.key, started_s := at_s, used_s := at_s } = id := rfl
  have hc : db.sessions.contains id = false := by
    rw [TableMap.contains_eq_isSome, hfresh]; rfl
  change if ShelfDb.sessionsRef.clashes db.sessions _ then _ else _
  rw [hcl]
  simp only [ShelfDb.sessionsRef, hkey, TableMap.insert_eq, hc,
    Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wpTotalFresh_pure]
  refine ⟨hfresh, by simp [TableMap.get_upsert], fun k hk => ?_, trivial, trivial⟩
  simp [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hk]

/-- **Closing a session commits and removes its row**, leaving every other session, upload and
sign-in state unchanged. -/
theorem closeSession_commits (sid : SessionId) {m : Moment} {db : ShelfDb} :
    (closeSession sid).wpTotal (fun _ db' =>
      db'.sessions.get sid.val = none ∧
      (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
      db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates) m db := by
  unfold closeSession
  rw [Auth.Rows.Sessions.wpTotal_close]
  refine ⟨by simp, fun k hk => ?_, rfl, rfl⟩
  simp [beq_eq_false_iff_ne.mpr hk]

/-- **Closing a session immediately revokes it.** After `closeSession sid` commits on `db`, its
row is gone from `db'.sessions`, every other session, upload and sign-in state is unchanged, and
`Auth.Rows.Sessions.holder` returns `none` for `sid` at any timestamp `at_s`. -/
theorem closeSession_revokes (config : Config) (sid : SessionId) (at_s : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShelfDb}
    (hclose : (closeSession sid).run m ids i db = .ok ((), db', i')) :
    db'.sessions.get sid.val = none ∧
    (∀ k, k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
    db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates ∧
    (Auth.Rows.Sessions.holder (eff := .read) (E := ShelfError) config.sessions ShelfDb.sessionsRef
      sid.val at_s).run m' ids' i₂ db' = .ok (none, db', i₂) := by
  obtain ⟨_, db₂, _, hrun, hpost⟩ := DbM.wpTotal_sound _ _ _ _ (closeSession_commits sid) ids i
  rw [hclose] at hrun
  cases hrun
  have href := (Auth.Rows.Sessions.close_refuses config.sessions ShelfDb.sessionsRef sid.val at_s
    m m' ids ids' i i' i₂ hclose).2
  exact ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, href⟩

/-- **The session prune keeps `ShelfInv`**: it writes only `sessions`. -/
theorem pruneSessions_preserves (config : Config) (cutoff_ms : Int64) :
    (pruneSessions cutoff_ms).Preserves (ShelfInv config) := by
  intro m db ⟨hone, hbound, hpend⟩
  unfold pruneSessions
  db_wp
  exact ⟨hone, hbound, hpend⟩

/-- **The session prune takes off exactly the sessions begun before `cutoff_ms / 1000`**, leaving
uploads and sign-in states unchanged. -/
theorem pruneSessions_takes (cutoff_ms : Int64) {m : Moment} {db : ShelfDb} :
    (pruneSessions cutoff_ms).wpTotal (fun _ db' =>
      (∀ kv, kv ∈ db'.sessions.entries ↔
        kv ∈ db.sessions.entries ∧ ¬ kv.2.started_s < cutoff_ms / 1000) ∧
      db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates) m db := by
  unfold pruneSessions
  db_wp
  intro kv
  simp only [TableMap.entries_deleteWhere, List.mem_filter]
  have hlt : (sessionStarted.lt (cutoff_ms / 1000)).eval kv.2 =
      decide (kv.2.started_s < cutoff_ms / 1000) := rfl
  simp [hlt]

/-- **Expired sessions are pruned**: `writes` holds `pruneSessions`, kept `config.session_s`,
which the pruner runs (`Lanes.Db.IO.Prune`). -/
theorem writes_prunes_sessions (config : Config) :
    ∃ p ∈ (writes config).prunes,
      p.retention_ms = config.session_s.val * 1000 ∧ p.run = pruneSessions :=
  ⟨{ name := "prune.sessions", retention_ms := config.session_s.val * 1000, run := pruneSessions },
    by simp [writes], rfl, rfl⟩

/-- **The prune keeps an id one member's, the shelf at most `maxFiles` uploads, and each member at
most `pendingMax` pending uploads**: it only takes uploads off. -/
theorem prunePending_preserves (config : Config) (cutoff_ms : Int64) :
    (prunePending cutoff_ms).Preserves (ShelfInv config) := by
  intro m db ⟨hone, hbound, hpend⟩
  unfold prunePending
  db_wp
  exact ⟨oneOwner_sub hone _ fun _ hz => (List.mem_filter.mp hz).1,
    bounded_le hbound _ (size_filter_le _ _ _),
    pendingBounded_le hpend _ fun mm => TableMap.countWhere_deleteWhere_le _ _ _⟩

/-- **The prune takes off exactly the pending uploads begun before its cutoff**: an upload stays
when its file is stored, or when it was begun at the cutoff or after; the sign-in states stay. -/
theorem prunePending_takes (cutoff_ms : Int64) {m : Moment} {db : ShelfDb} :
    (prunePending cutoff_ms).wpTotal (fun _ db' =>
      (∀ kv, kv ∈ db'.uploads.entries ↔
        kv ∈ db.uploads.entries ∧ ¬(kv.2.state = .pending ∧ kv.2.begun_ms < cutoff_ms)) ∧
      db'.oauthStates = db.oauthStates) m db := by
  unfold prunePending
  db_wp
  intro kv
  have hpend : pending.eval kv.2 = (UploadState.bytes? kv.2.state).isNone := rfl
  simp only [TableMap.entries_deleteWhere, List.mem_filter, WhereClause.and_eval, hpend]
  have hlt : (uploads.col.begun_ms.lt cutoff_ms).eval kv.2 = decide (kv.2.begun_ms < cutoff_ms) := rfl
  rw [hlt]
  cases kv.2.state <;> simp [UploadState.bytes?]

/-- **Pending uploads are pruned**: `writes` holds the prune of pending uploads (`prunePending`),
kept `pendingRetention_ms`, which the pruner runs (`Lanes.Db.IO.Prune`). -/
theorem writes_prunes_pending (config : Config) :
    ∃ p ∈ (writes config).prunes,
      p.retention_ms = pendingRetention_ms config ∧ p.run = prunePending :=
  ⟨{ name := "prune.uploads", retention_ms := pendingRetention_ms config, run := prunePending },
    by simp [writes], rfl, rfl⟩

/-- **A pending upload is not pruned while its `uploaded` may still come.** The pruner runs each
prune of `writes` at `now_ms` with the cutoff `now_ms - retention_ms` (`Lanes.Db.IO.Prune`). Every
such run up to an upload's form's expiry and the grace after it (`Config.upload_s`,
`Config.prune_grace_s`) leaves the
upload as it was, whichever prune it is: an upload begun before its form expired has the grace to
reach the store and be listed. -/
theorem pendingPrune_spares (config : Config) {k : Member × FileId} {u : Upload} {db : ShelfDb}
    (m : Moment) (begun_ms now_ms : Nat) (hget : db.uploads.get k = some u)
    (hbegun : u.begun_ms = Int64.ofNat begun_ms) (hsmall : begun_ms < 2 ^ 63)
    (hnow : now_ms ≤ begun_ms + (config.upload_s.val + config.prune_grace_s.val) * 1000) :
    ∀ p ∈ (writes config).prunes,
      (p.run (Int64.ofNat (now_ms - p.retention_ms))).wpTotal
        (fun _ db' => db'.uploads.get k = db.uploads.get k) m db := by
  intro p hp
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (Auth.Rows.OAuthStates.wpTotal_pruneBefore ShelfDb.oauthStatesRef _ _ _ _ _ m db).mpr rfl
  · simp only [prunePending]
    db_wp
    have hcut : now_ms - pendingRetention_ms config ≤ begun_ms := by
      simp only [pendingRetention_ms]; omega
    have hkeep : ¬ u.begun_ms < Int64.ofNat (now_ms - pendingRetention_ms config) := by
      rw [hbegun, Int64.lt_iff_toInt_lt, Int64.toInt_ofNat_of_lt hsmall,
        Int64.toInt_ofNat_of_lt (by omega)]
      omega
    have hlt : (uploads.col.begun_ms.lt (Int64.ofNat (now_ms - pendingRetention_ms config))).eval u =
        decide (u.begun_ms < Int64.ofNat (now_ms - pendingRetention_ms config)) := rfl
    simp [hget, hlt, hkeep]
  · simp only [pruneSessions]
    db_wp

/-- The empty database, which the shelf starts from, has no upload. -/
theorem first_keeps (config : Config) : ShelfInv config ShelfDb.empty :=
  ⟨(fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩

/-- **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most
`pendingMax` pending uploads, in SQL.** Every raw database the store reaches, running as SQL any
transaction the shelf writes (`writes`: its commands and the prunes of sign-in states, pending
uploads, and expired sessions), stores a `ShelfDb` in which an id is one member's, at most
`maxFiles` uploads are, and each member holds at most `pendingMax` pending uploads. -/
theorem shelfInv_always (config : Config) : (writes config).Always (ShelfInv config) := by
  refine App.Writes.always ShelfDb.stores_empty (first_keeps config)
    { commands := cmd_preserves config, workers := fun _ hw => (by cases hw), prunes := fun p hp => ?_ }
  -- Each prune listed keeps it, whichever are: no step names one by its place in the list.
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals first
    | exact prunePending_preserves config
    | exact pruneSessions_preserves config
    | exact fun cutoff =>
        DbM.preserves_of_writesOnly_one (Auth.Rows.OAuthStates.pruneBefore_writesOnly _ cutoff)
          (fun _ _ hinv => hinv)

/-- **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most
`pendingMax` pending uploads, through the router.** In every state `Check.Service.model` reaches of
any setup from a database satisfying `ShelfInv config` whose every task is a request through
`Web.router` (`route`), a prune of pending uploads or expired sessions, opening a session
(`openSession`), or an outside call (such as a browser's `granted` upload or an outside `put` or
`delete`): under every interleaving of their steps, with crashes, store calls failed or not
answered that commit late or never, and any answer of the outside or none. -/
theorem shelfInv_served {X R D OE : Type} [BEq X] (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config)
    (app : Service.Setup X ShelfDb ShelfError StoreCall StoreAnswer R D OE)
    (hdb : ShelfInv config app.db)
    (htask : ∀ x, (∃ observe request, app.task x = route config s signIn observe request) ∨
      (∃ cutoff_ms, ∃ f : Db.Outcome ShelfError Nat → R,
        app.task x = .txn (prunePending cutoff_ms) fun o => .done (f o)) ∨
      (∃ cutoff_ms, ∃ f : Db.Outcome ShelfError Nat → R,
        app.task x = .txn (pruneSessions cutoff_ms) fun o => .done (f o)) ∨
      (∃ who at_s, ∃ f : Db.Outcome ShelfError SessionId → R,
        app.task x = .txn (openSession who at_s) fun o => .done (f o)) ∨
      ∃ req deadline_ms, ∃ f : Model.Rpc.Reply StoreAnswer → R,
        app.task x = .call req deadline_ms fun reply => .done (f reply))
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun st => ShelfInv config st.db :=
  Service.invariant app hdb (fun x => by
    rcases htask x with ⟨observe, request, h⟩ | ⟨cutoff_ms, f, h⟩ | ⟨cutoff_ms, f, h⟩ |
      ⟨who, at_s, f, h⟩ | ⟨req, d, f, h⟩ <;> rw [h]
    · exact (routes config).task_preserves _ (cmd_preserves config) _
    · exact ⟨prunePending_preserves config cutoff_ms, fun _ => trivial⟩
    · exact ⟨pruneSessions_preserves config cutoff_ms, fun _ => trivial⟩
    · exact ⟨cmd_preserves config (.openSession who at_s), fun _ => trivial⟩
    · exact fun _ => trivial)
    (htaskAt := htaskAt)

end Shelf
