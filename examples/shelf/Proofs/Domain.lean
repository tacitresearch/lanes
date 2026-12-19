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
        cases hget : db.uploads.get (who, file) with
        | none => db_wp
        | some u =>
          dsimp only
          cases hst : u.state with
          | pending =>
            dsimp only
            db_wp
            intro hkey
            obtain ⟨hko, hki⟩ := (Bool.and_eq_true _ _).mp hkey
            have hko : u.owner = who := beq_iff_eq.mp hko
            have hki : u.id = file := beq_iff_eq.mp hki
            have hne' : k ≠ (u.owner, u.id) := by simpa [hko, hki] using hne
            simp [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hne']
          | stored _ => dsimp only; db_wp
    case delete who file =>
      unfold cmdHandler delete
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp only [TableMap.get_deleteReturning_fst]
      cases db.uploads.get (who, file) with
      | none => dsimp only; db_wp; simp [beq_eq_false_iff_ne.mpr hne]
      | some u =>
        dsimp only
        db_wp
        refine ShelfDb.deletesQueue.wp_enqueueWithId _ _ _ m _ ?_ ?_
        · intro _ _; simp [ShelfDb.deletesQueue_ref, beq_eq_false_iff_ne.mpr hne]
        · intro _ _; simp [beq_eq_false_iff_ne.mpr hne]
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

/-- **A file the store holds is listed with its size.** When the member's pending upload is stored
under its own key, a `seen` with the size the store gave commits, answers `listed`, and stores
that size on the upload, leaving every other upload, the sign-in states, and the delete outbox as
they were. -/
theorem seen_lists (who : Member) (file : FileId) (bytes : Bytes) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u)
    (hkey : (u.owner, u.id) = (who, file)) (hpend : u.state = .pending) :
    (seen who file (.stored bytes)).wpTotal (fun a db' =>
      a = .listed ∧
      db'.uploads.get (who, file) = some { u with state := .stored bytes } ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates ∧ db'.deletes = db.deletes) m db := by
  obtain ⟨owner, id, state, begun_ms⟩ := u
  simp only [Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl⟩ := hkey
  subst hpend
  unfold seen
  db_wp
  simp only [hget, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  db_wp
  refine ⟨by simp [TableMap.get_upsert], fun k hk => ?_⟩
  simp [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hk]

/-- **An upload already stored is refused by `seen`.** Once an upload has been recorded with a
size, a later `seen` commits, answers `notSeen`, and leaves the database as it was, so a member
cannot overwrite size metadata after `seen`. -/
theorem seen_refuses_already_stored (who : Member) (file : FileId) (prev : Bytes) (head : Head)
    {m : Moment} {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u)
    (hstored : u.state = .stored prev) :
    (seen who file head).wpTotal (fun a db' => a = .notSeen ∧ db' = db) m db := by
  cases head with
  | missing => unfold seen; db_wp
  | stored bytes =>
    unfold seen
    db_wp
    simp [hget, hstored]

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

/-- The delete outbox table has no unique index other than its key. -/
theorem deletes_keyIndexed : Jobs.Queue.KeyIndexed ShelfDb.deletesQueue :=
  Jobs.Queue.KeyIndexed.of_codec _ rfl

/-- The outbox job `delete` enqueues for `file` begun at `begun_ms` and deleted at `now_ms`. -/
def deleteJob (config : Config) (begun_ms now_ms : Int64) (file : FileId) : Jobs.Job DeleteJob :=
  { id := file.val, key := deleteKey file, work := { file }
    due_ms := deleteDueMs config begun_ms now_ms, status := .pending, attempts := 0, lease := 0
    every_ms := 0, created_at_ms := now_ms }

/-- Every `deleteJob` row fits well below the outbox's headroom (`Queue.fitsHeadroom`), since its
key is a valid `S3.Key` (at most 1024 bytes) and its JSON payload has one `Int64` field (at most
60 bytes). -/
theorem deleteJob_fitsHeadroom (config : Config) (begun_ms now_ms : Int64) (file : FileId) :
    ShelfDb.deletesQueue.fitsHeadroom (deleteJob config begun_ms now_ms file) = true := by
  apply ShelfDb.deletesQueue.fitsHeadroom_of_bounds (kMax := 1024) (wMax := 60)
  · exact (S3.Key.numbered "files/" file.val.toUInt64).property.2
  · change (Json.compress (toJson ({ file } : DeleteJob))).utf8ByteSize ≤ 60
    have hobj : toJson ({ file } : DeleteJob) =
        Json.mkObj ([("file", Json.num file.val.toInt)].filter (·.2 != .null)) := rfl
    rw [hobj]
    have hbound := Json.utf8ByteSize_compress_mkObj_filter (·.2 != .null)
      [("file", Json.num file.val.toInt)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hbound
    have h1 := Json.utf8ByteSize_compress_num_int64 file.val
    have hk1 : "file".utf8ByteSize = 4 := by decide
    omega

/-- **A member's upload is taken off the shelf.** A `delete` of an upload the member has either
commits, answers `deleted`, and removes it (leaving every other upload and the sign-in states as
they were), or aborts if the delete queue already holds another job under the same id. -/
theorem delete_removes (config : Config) (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u) :
    (delete config who file).wpResult (fun a db' =>
      a = .deleted ∧ db'.uploads.get (who, file) = none ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates)
      (fun e => e = .idTaken) m db := by
  unfold delete
  db_wp
  simp only [TableMap.get_deleteReturning_fst, hget]
  db_wp
  refine ShelfDb.deletesQueue.wpResult_enqueueWithId _ _ _ _ m _ ?_ ?_ ?_ ?_
  · dsimp only; intro _ _
    refine ⟨by simp [ShelfDb.deletesQueue_ref], fun k hk => ?_, rfl⟩
    simp [ShelfDb.deletesQueue_ref, beq_eq_false_iff_ne.mpr hk]
  · intro _ _
    refine ⟨by simp, fun k hk => ?_, rfl⟩
    simp [beq_eq_false_iff_ne.mpr hk]
  · dsimp only; intro _ _ _; rfl
  · intro hno
    exact Bool.noConfusion
      (hno.symm.trans (deleteJob_fitsHeadroom config u.begun_ms (Int64.ofNat m.now_ms) file))

/-- **Deleting an upload atomically enqueues a pending S3 `DELETE` job decoding to `DeleteJob.mk file`
scheduled after form expiry + grace.** When a member deletes their upload, the same transaction
removes the upload row and either inserts a pending job at `file.val` that decodes to
`DeleteJob.mk file` with `key = deleteKey file` and `due_ms = deleteDueMs config u.begun_ms now_ms`,
or finds a job already queued under `deleteKey file` (or aborts with `.idTaken` on a colliding job
id). -/
theorem delete_queues_object_delete (config : Config) (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u) :
    (delete config who file).wpResult (fun a db' =>
      a = .deleted ∧ db'.uploads.get (who, file) = none ∧
      ((∃ row j,
          db'.deletes.get file.val = some row ∧
          ShelfDb.deletesQueue.decodeJobRow row = some j ∧
          j = deleteJob config u.begun_ms (Int64.ofNat m.now_ms) file ∧
          j.work = { file } ∧ j.status = .pending ∧ j.key = deleteKey file ∧
          j.due_ms = deleteDueMs config u.begun_ms (Int64.ofNat m.now_ms)) ∨
        ∃ id row, db.deletes.get id = some row ∧ row.key = deleteKey file ∧ db'.deletes = db.deletes))
      (fun e => e = .idTaken) m db := by
  unfold delete
  db_wp
  simp only [TableMap.get_deleteReturning_fst, hget]
  db_wp
  refine ShelfDb.deletesQueue.wpResult_enqueueWithId _ _ _ _ m _ ?_ ?_ ?_ ?_
  · dsimp only; intro _ hcf
    simp only [ShelfDb.deletesQueue_ref, ShelfDb.deletesRef_getMap] at hcf
    let j := deleteJob config u.begun_ms (Int64.ofNat m.now_ms) file
    refine ⟨by simp [ShelfDb.deletesQueue_ref], .inl ⟨ShelfDb.deletesQueue.encodeJobRow j, j, ?_,
      ShelfDb.deletesQueue.decodeJobRow_encodeJobRow j, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [ShelfDb.deletesQueue_ref, ShelfDb.deletesRef_getMap, ShelfDb.deletesRef_setMap,
      TableMap.insert_eq, hcf, Bool.false_eq_true, ↓reduceIte, TableMap.get_upsert, beq_self_eq_true]
    rfl
  · intro r hr
    refine ⟨by simp, .inr ?_⟩
    obtain ⟨⟨k, hgetr⟩, hpred⟩ := TableMap.mem_scanInOrder hr
    refine ⟨k, r, hgetr, ?_, rfl⟩
    exact beq_iff_eq.mp hpred
  · dsimp only; intro _ _ _; rfl
  · intro hno
    exact Bool.noConfusion
      (hno.symm.trans (deleteJob_fitsHeadroom config u.begun_ms (Int64.ofNat m.now_ms) file))

/-- **When no delete job is yet queued for `file`, `delete` cannot abort (`fun _ => False`) and
atomically enqueues a fresh pending `DeleteJob.mk file` scheduled at `deleteDueMs`.** -/
theorem delete_queues_fresh (config : Config) (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u)
    (hfresh : db.deletes.get file.val = none)
    (hnoKey : ∀ id row, db.deletes.get id = some row → row.key ≠ deleteKey file) :
    (delete config who file).wpResult (fun a db' =>
      a = .deleted ∧ db'.uploads.get (who, file) = none ∧
      ∃ row j,
        db'.deletes.get file.val = some row ∧
        ShelfDb.deletesQueue.decodeJobRow row = some j ∧
        j.work = { file } ∧ j.status = .pending ∧ j.key = deleteKey file ∧
        j.due_ms = deleteDueMs config u.begun_ms (Int64.ofNat m.now_ms))
      (fun _ => False) m db := by
  have hcl : ShelfDb.deletesQueue.ref.clashes db.deletes
      (ShelfDb.deletesQueue.encodeJobRow (deleteJob config u.begun_ms (Int64.ofNat m.now_ms) file)) =
      false := by
    rw [deletes_keyIndexed, List.any_eq_false]
    intro kv hkv h
    have hkeq : kv.2.key = deleteKey file := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
    exact hnoKey kv.1 kv.2 ((TableMap.get_some_iff_mem _ _ _).mpr hkv) hkeq
  have hcf : db.deletes.contains file.val = false := by
    rw [TableMap.contains_eq_isSome, hfresh]; rfl
  unfold delete
  db_wp
  simp only [TableMap.get_deleteReturning_fst, hget]
  db_wp
  refine ShelfDb.deletesQueue.wpResult_enqueueWithId _ _ _ (fun _ => False) m _ ?_ ?_ ?_ ?_
  · dsimp only; intro _ _
    let j := deleteJob config u.begun_ms (Int64.ofNat m.now_ms) file
    refine ⟨by simp [ShelfDb.deletesQueue_ref], ShelfDb.deletesQueue.encodeJobRow j, j, ?_,
      ShelfDb.deletesQueue.decodeJobRow_encodeJobRow j, rfl, rfl, rfl, rfl⟩
    simp only [ShelfDb.deletesQueue_ref, ShelfDb.deletesRef_getMap, ShelfDb.deletesRef_setMap,
      TableMap.insert_eq, hcf, Bool.false_eq_true, ↓reduceIte, TableMap.get_upsert, beq_self_eq_true]
    rfl
  · intro r hr
    obtain ⟨⟨k, hgetr⟩, hpred⟩ := TableMap.mem_scanInOrder hr
    exact absurd (beq_iff_eq.mp hpred) (hnoKey k r hgetr)
  · dsimp only; intro _ hbad _
    simp only [ShelfDb.deletesQueue_ref, ShelfDb.deletesRef_getMap] at hbad hcl
    rcases hbad with hbad | hbad
    · exact Bool.noConfusion (hbad.symm.trans hcl)
    · exact Bool.noConfusion (hbad.symm.trans hcf)
  · intro hno
    exact Bool.noConfusion
      (hno.symm.trans (deleteJob_fitsHeadroom config u.begun_ms (Int64.ofNat m.now_ms) file))

/-- **An upload that is not the member's is refused.** A `delete` of an id the member has no
upload under commits and answers `refused`, with every upload and the delete outbox as they were. -/
theorem delete_refused (config : Config) (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (delete config who file).wpTotal (fun a db' =>
      a = .refused ∧ (∀ k, db'.uploads.get k = db.uploads.get k) ∧ db'.deletes = db.deletes) m db := by
  unfold delete
  db_wp
  simp only [TableMap.get_deleteReturning_fst, hget]
  db_wp
  intro k
  simp only [TableMap.get_deleteReturning_snd]
  split <;> simp_all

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
      cases hv : db.uploads.get (who, file) with
      | none => db_wp; exact ⟨hone, hbound, hpend⟩
      | some v =>
        dsimp only
        cases hst : v.state with
        | stored _ => db_wp; exact ⟨hone, hbound, hpend⟩
        | pending =>
          dsimp only
          db_wp
          refine ⟨fun hkey => ?_, fun _ => ⟨hone, hbound, hpend⟩⟩
          obtain ⟨hko, hki⟩ := (Bool.and_eq_true _ _).mp hkey
          have hko : v.owner = who := beq_iff_eq.mp hko
          have hki : v.id = file := beq_iff_eq.mp hki
          have hle := TableMap.countWhere_update_le db.uploads (who, file)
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
          have hinv' : ShelfInv config
              { db with uploads := db.uploads.upsert (who, file) { v with state := .stored bytes } } :=
            ⟨h, bounded_le hbound _ hle, pendingBounded_le hpend _ hple⟩
          simpa [hko, hki] using hinv'
  case delete who file =>
    unfold cmdHandler delete
    db_wp
    have hsub : ∀ kv ∈ (db.uploads.deleteReturning (who, file)).2.entries, kv ∈ db.uploads.entries :=
      fun kv hkv => (TableMap.get_some_iff_mem _ _ _).mp
        (TableMap.get_deleteReturning_mem ((TableMap.get_some_iff_mem _ _ _).mpr hkv))
    have hsz : (db.uploads.deleteReturning (who, file)).2.size ≤ db.uploads.size := by
      have h1 := TableMap.countWhere_deleteReturning_le db.uploads (who, file) (fun _ => true)
      simpa [TableMap.countWhere_true] using h1
    have h : ShelfInv config { db with uploads := (db.uploads.deleteReturning (who, file)).2 } :=
      ⟨oneOwner_sub hone _ hsub,
        bounded_le hbound _ hsz,
        pendingBounded_le hpend _ fun mm => TableMap.countWhere_deleteReturning_le _ _ _⟩
    simp only [TableMap.get_deleteReturning_fst]
    cases db.uploads.get (who, file) with
    | none => dsimp only; db_wp; exact h
    | some u =>
      dsimp only
      db_wp
      refine ShelfDb.deletesQueue.wp_enqueueWithId _ _ _ m _ ?_ ?_
      · dsimp only; intro _ _; exact h
      · intro _ _; exact h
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
    (Auth.Rows.Sessions.pruneBefore (E := ShelfError) ShelfDb.sessionsRef (cutoff_ms / 1000)).Preserves
      (ShelfInv config) :=
  DbM.preserves_of_writesOnly_one
    (Auth.Rows.Sessions.pruneBefore_writesOnly ShelfDb.sessionsRef (cutoff_ms / 1000))
    (fun _ _ hinv => hinv)

/-- **The session prune takes off exactly the sessions begun before `cutoff_ms / 1000`**, leaving
uploads and sign-in states unchanged. -/
theorem pruneSessions_takes (cutoff_ms : Int64) {m : Moment} {db : ShelfDb} :
    (Auth.Rows.Sessions.pruneBefore (E := ShelfError) ShelfDb.sessionsRef (cutoff_ms / 1000)).wpTotal
      (fun _ db' =>
        (∀ kv, kv ∈ db'.sessions.entries ↔
          kv ∈ db.sessions.entries ∧ ¬ kv.2.started_s < cutoff_ms / 1000) ∧
        db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates) m db := by
  rw [Auth.Rows.Sessions.wpTotal_pruneBefore ShelfDb.sessionsRef (cutoff_ms / 1000)]
  refine ⟨fun kv => ?_, rfl, rfl⟩
  simp [TableMap.entries_deleteWhere, List.mem_filter]

/-- **Expired sessions are pruned**: `writes` holds the library's prune of the sessions begun
before its cutoff (`Auth.Rows.Sessions.pruneTask`), kept `config.session_s`, which the pruner runs
(`Lanes.Db.IO.Prune`). -/
theorem writes_prunes_sessions (config : Config) :
    ∃ p ∈ (writes config).prunes,
      p.retention_ms = config.session_s.val * 1000 ∧
        ∀ cutoff_ms, p.run cutoff_ms =
          Auth.Rows.Sessions.pruneBefore ShelfDb.sessionsRef (cutoff_ms / 1000) :=
  ⟨Auth.Rows.Sessions.pruneTask config.sessions ShelfDb.sessionsRef, by simp [writes], rfl,
    fun _ => rfl⟩

/-- **Every web command only grows `ShelfDb.deletesQueue`.** No command of the shelf's router
ever drops, rewrites, or tampers with existing jobs or leases in the S3 delete outbox: `delete`
only enqueues, and every other command leaves `deletes` unchanged. -/
theorem cmd_deletes_grew (config : Config) {R : Type} (cmd : ShelfCmd R) (m : Moment)
    (db : ShelfDb) :
    ((cmdHandler config).run cmd).wp (fun _ db' => ShelfDb.deletesQueue.Grew db db') m db := by
  have hrefl : ∀ {db₁ : ShelfDb}, db₁.deletes = db.deletes → ShelfDb.deletesQueue.Grew db db₁ :=
    fun h =>
      ⟨fun id r hr => by simpa [ShelfDb.deletesQueue_ref, h] using hr,
       fun id r hr hn => by simp [ShelfDb.deletesQueue_ref, h] at hr hn; rw [hn] at hr; cases hr⟩
  cases cmd
  case begin who =>
    unfold cmdHandler begin count pendingCount
    db_wp
    exact ⟨fun _ => hrefl rfl, fun _ => ⟨fun _ => hrefl rfl, fun _ _ _ => hrefl rfl⟩⟩
  case seen who file head =>
    cases head with
    | missing => unfold cmdHandler seen; db_wp; exact hrefl rfl
    | stored bytes =>
      unfold cmdHandler seen
      db_wp
      cases db.uploads.get (who, file) with
      | none => db_wp; exact hrefl rfl
      | some u =>
        dsimp only
        cases u.state with
        | pending => dsimp only; db_wp; exact ⟨fun _ => hrefl rfl, fun _ => hrefl rfl⟩
        | stored _ => dsimp only; db_wp; exact hrefl rfl
  case delete who file =>
    unfold cmdHandler delete
    db_wp
    simp only [TableMap.get_deleteReturning_fst]
    cases db.uploads.get (who, file) with
    | none => dsimp only; db_wp; exact hrefl rfl
    | some u =>
      dsimp only
      db_wp
      refine ShelfDb.deletesQueue.wp_enqueueWithId_grew deletes_keyIndexed _ _ _ m _ fun _ _ hg => ?_
      exact (hrefl rfl).trans hg
  case openSession who at_s =>
    unfold cmdHandler openSession
    db_wp
    intro id; split
    · exact hrefl rfl
    · trivial
  case closeSession sid =>
    unfold cmdHandler closeSession
    db_wp
    exact hrefl rfl
  case claimOAuthState state expires_ms =>
    unfold cmdHandler
    db_wp
    exact hrefl rfl

/-- **Every transaction of `deleteWorker` keeps `ShelfInv`**: the delete worker only writes the
`deletes` outbox table, leaving `uploads` untouched. -/
theorem deleteWorker_preserves (config : Config) :
    CmdPreserves (deleteWorker config).handler.run (ShelfInv config) := by
  have hset : ∀ (db₁ : ShelfDb) t, ShelfInv config db₁ →
      ShelfInv config (ShelfDb.deletesQueue.ref.setMap db₁ t) := fun _ _ h => h
  intro _ cmd m db hinv
  refine Lease.wp_cmdHandler ShelfDb.deletesQueue config.jobs (fun _ => Pure.pure ())
    (fun _ _ _ => Pure.pure ()) cmd m db hinv ?_ ?_ ?_
  · intro id db₁ h₁
    refine ShelfDb.deletesQueue.wp_claim config.jobs _ id _ (fun _ db' => ShelfInv config db') m db₁ h₁ ?_ ?_
    · intro _ _ _ _ _ _ _ _ _ _
      exact Jobs.Queue.ToldWp.of_wp ShelfDb.deletesQueue (hset _ _ h₁)
        (fun _ => by db_wp; exact hset _ _ h₁)
    · intro _ _ _ _ _ _ _ _
      exact Jobs.Queue.ToldWp.of_wp ShelfDb.deletesQueue (hset _ _ h₁)
        (fun _ => by db_wp; exact hset _ _ h₁)
  · intro id lease verdict
    refine ShelfDb.deletesQueue.wp_finishWith config.jobs _ id lease _ verdict
      (fun _ db' => ShelfInv config db') m db hinv ?_
    intro _ _ _ _ _ _ _ _ _
    exact Jobs.Queue.ToldWp.of_wp ShelfDb.deletesQueue (hset _ _ hinv)
      (fun _ => by db_wp; exact hset _ _ hinv)
  · intro _ _ _ db₁ h₁
    db_wp; exact h₁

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
  · exact (Auth.Rows.Sessions.wpTotal_pruneBefore ShelfDb.sessionsRef _ _ _ _ _ m db).mpr rfl

/-- The empty database, which the shelf starts from, has no upload. -/
theorem first_keeps (config : Config) : ShelfInv config ShelfDb.empty :=
  ⟨(fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩

/-- **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most
`pendingMax` pending uploads, in SQL.** Every raw database the store reaches, running as SQL any
transaction the shelf writes (`writes`: its commands, its S3 delete worker, and the prunes of
sign-in states, pending uploads, and expired sessions), stores a `ShelfDb` in which an id is one
member's, at most
`maxFiles` uploads are, and each member holds at most `pendingMax` pending uploads. -/
theorem shelfInv_always (config : Config) : (writes config).Always (ShelfInv config) := by
  refine App.Writes.always ShelfDb.stores_empty (first_keeps config)
    { commands := cmd_preserves config
      workers := fun w hw => by
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        exact deleteWorker_preserves config
      prunes := fun p hp => ?_ }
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
        app.task x =
          .txn (Auth.Rows.Sessions.pruneBefore ShelfDb.sessionsRef (cutoff_ms / 1000)) fun o =>
            .done (f o)) ∨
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
