import Lanes.Proofs
import Shelf.Web

/-!
The shelf's per-owner isolation and SQL-level `App.Spec` proofs. Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a command leaves
every upload belonging to a member it is not made as (`ShelfCmd.MadeAs`) untouched; the
sign-in's, made as no one, leaves every upload untouched. -/
theorem only_uploader_deletes (config : Config) {R : Type} (cmd : ShelfCmd R) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : ShelfDb} {a : R} {i' : Nat}
    (h : ((cmdHandler config).run cmd).run m ids i db = .ok (a, db', i'))
    (k : Member × Int64) (other : ¬ cmd.MadeAs k.1) :
    db'.uploads.get k = db.uploads.get k := by
  have hwp : ((cmdHandler config).run cmd).wp (fun _ d => d.uploads.get k = db.uploads.get k)
      m db := by
    cases cmd with
    | begin who =>
      unfold cmdHandler begin onShelf
      db_wp
      intro hlt id
      have hne : k ≠ (who, id) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [ShelfDb.uploadsRef_codec, ShelfDb.uploadsCodec, uploads.keyOf_eq,
        TableMap.get_insert_snd, beq_eq_false_iff_ne.mpr hne]
    | seen who file size =>
      cases size with
      | none =>
        unfold cmdHandler seen
        db_wp
      | some n =>
        unfold cmdHandler seen
        db_wp
        have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
        simp [ShelfDb.uploadsRef_codec, ShelfDb.uploadsCodec, uploads.keyOf_eq,
          TableMap.get_update_snd, beq_eq_false_iff_ne.mpr hne]
    | delete who file =>
      unfold cmdHandler delete
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [beq_eq_false_iff_ne.mpr hne]
    | claimOAuthState state expires_ms =>
      unfold cmdHandler Auth.Rows.OAuthStates.claim
      db_wp
  exact DbM.wp_sound _ _ _ _ hwp ids i a db' i' h

/-- Claiming an OAuth callback state touches only `oauthStates` and leaves `uploads` unchanged. -/
theorem claimOAuthState_preserves_uploads (state : String) (expires_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : ShelfDb} {ok : Bool} {i' : Nat}
    (h : (Auth.Rows.OAuthStates.claim (E := ShelfError) ShelfDb.oauthStatesRef state expires_ms).run
      m ids i db = .ok (ok, db', i')) :
    db'.uploads = db.uploads := by
  have hwp :
      (Auth.Rows.OAuthStates.claim (E := ShelfError) ShelfDb.oauthStatesRef state expires_ms).wp
        (fun _ d => d.uploads = db.uploads) m db := by
    rw [Auth.Rows.OAuthStates.claim, TableRef.wp_insert]
    split <;> rfl
  exact DbM.wp_sound _ _ _ _ hwp ids i ok db' i' h

/-! ## What each request stores and answers -/

/-- The uploads `onShelf` reads from a database (specification helper). -/
def shelfOf (config : Config) (db : ShelfDb) : List Upload :=
  (ShelfDb.uploadsRef.scanWhereOp .true_ .pk config.maxFiles).eval db

/-- **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits,
answers `full`, and leaves the database as it was. -/
theorem begin_full (config : Config) (who : Member) {m : Moment} {db : ShelfDb}
    (hfull : config.maxFiles ≤ (shelfOf config db).length) :
    (begin config who).wpTotal (fun a db' => a = .full ∧ db' = db) m db := by
  unfold begin onShelf
  db_wp
  exact fun h => absurd hfull h

/-- **An upload begun is stored unseen, under a free id.** Below `maxFiles`, a `begin` either
commits, answers the form of the id drawn, which no upload of the member had, and stores that
upload with no size, leaving every other upload and the sign-in states as they were; or it
aborts because the id drawn is taken. -/
theorem begin_stores (config : Config) (who : Member) {m : Moment} {db : ShelfDb}
    (hroom : (shelfOf config db).length < config.maxFiles) :
    (begin config who).wpResult (fun a db' =>
      ∃ id, a = .form id ∧ db.uploads.get (who, id) = none ∧
        db'.uploads.get (who, id) = some { owner := who, id, size := none } ∧
        (∀ k, k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
        db'.oauthStates = db.oauthStates)
      (fun e => e = .idTaken) m db := by
  unfold begin onShelf
  db_wp [ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_codec,
    ShelfDb.uploadsCodec, uploads.keyOf_eq, TableMap.insert]
  refine ⟨fun h => absurd hroom (Nat.not_lt.mpr h), fun _ id => ?_⟩
  by_cases hc : db.uploads.contains (who, id) = true
  · simp [hc]
  · have hnone : db.uploads.get (who, id) = none := by simpa [TableMap.contains] using hc
    simp [hc, hnone]
    exact fun k id' hk hki hid => absurd hid (hk hki)

/-- **An upload the store holds is listed with its size.** When the member began the upload, a
`seen` with the size the store gave commits, answers `listed`, and stores that size on the
upload, leaving every other upload and the sign-in states as they were. -/
theorem seen_lists (who : Member) (file : Int64) (n : Nat) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u) :
    (seen who file (some n)).wpTotal (fun a db' =>
      a = .listed ∧
      db'.uploads.get (who, file) =
        some { owner := who, id := file, size := some (Int64.ofNat n) } ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates) m db := by
  unfold seen
  db_wp [ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_codec,
    ShelfDb.uploadsCodec, uploads.keyOf_eq]
  simp_all [TableMap.update, TableMap.updateReturning]

/-- **An upload the member did not begin is not listed.** A `seen` of an id the member has no
upload under commits, answers `notSeen`, and leaves the database as it was. -/
theorem seen_unknown (who : Member) (file : Int64) (size : Option Nat)
    {m : Moment} {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (seen who file size).wpTotal (fun a db' => a = .notSeen ∧ db' = db) m db := by
  cases size <;> unfold seen
  · db_wp
  · db_wp [ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_codec,
      ShelfDb.uploadsCodec, uploads.keyOf_eq]
    simp_all [TableMap.update, TableMap.updateReturning]

/-- **A member's upload is taken off the shelf.** A `delete` of an upload the member has
commits, answers `deleted`, and removes it, leaving every other upload and the sign-in states
as they were. -/
theorem delete_removes (who : Member) (file : Int64) {m : Moment}
    {db : ShelfDb} {u : Upload} (hget : db.uploads.get (who, file) = some u) :
    (delete who file).wpTotal (fun a db' =>
      a = .deleted ∧ db'.uploads.get (who, file) = none ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates) m db := by
  unfold delete
  db_wp [ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_setMap]
  simp_all [TableMap.contains]

/-- **An upload that is not the member's is refused.** A `delete` of an id the member has no
upload under commits and answers `refused`, with every upload as it was. -/
theorem delete_refused (who : Member) (file : Int64) {m : Moment}
    {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (delete who file).wpTotal (fun a db' =>
      a = .refused ∧ ∀ k, db'.uploads.get k = db.uploads.get k) m db := by
  unfold delete
  db_wp [ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_setMap]
  simp_all [TableMap.contains]

/-- **The shelf lists only uploads the store holds.** Every upload on the shelf a member sees
has a size. -/
theorem list_seen (config : Config) (m : Moment) (db : ShelfDb) :
    (listed config).wpTotal (fun files db' =>
      (∀ u ∈ files, u.size.isSome = true) ∧ db' = db) m db := by
  unfold listed onShelf
  db_wp
  simp

/-- **A sign-in state is claimed once.** Claiming a state that is stored commits, answers
`false`, and leaves the database as it was; claiming one that is not answers `true` and stores
it. -/
theorem claimOAuthState_once (config : Config) (state : String) (expires_ms : Int64) {m : Moment}
    {db : ShelfDb} :
    ((cmdHandler config).run (.claimOAuthState state expires_ms)).wpTotal (fun ok db' =>
      if db.oauthStates.contains state then ok = false ∧ db' = db
      else ok = true ∧ db'.oauthStates.get state = some { state, expires_ms } ∧
        db'.uploads = db.uploads) m db := by
  show (Auth.Rows.OAuthStates.claim (E := ShelfError) ShelfDb.oauthStatesRef state expires_ms).wpTotal
    _ m db
  rw [Auth.Rows.OAuthStates.claim, TableRef.wpTotal_insert,
    TableRef.clashes_eq_false_of_no_unique (by rfl)]
  have hk : ShelfDb.oauthStatesCodec.keyOf { state, expires_ms } = state := rfl
  by_cases hc : db.oauthStates.contains state = true <;>
    simp [hc, hk, ShelfDb.oauthStatesRef_getMap, ShelfDb.oauthStatesRef_setMap, TableMap.insert]

/-- Every upload row is stored under its own `(owner, id)` primary key. -/
def UploadsKeyed (db : ShelfDb) : Prop :=
  ∀ k u, db.uploads.get k = some u → (u.owner, u.id) = k

private theorem begin_preserves_keyed (config : Config) (who : Member) :
    DbM.Preserves (begin config who) UploadsKeyed := by
  intro m db hinv
  unfold begin onShelf
  db_wp
  refine ⟨fun _ => hinv, fun _ id _ k u hget => ?_⟩
  simp only [ShelfDb.uploadsRef_codec,
    ShelfDb.uploadsCodec, uploads.keyOf_eq, TableMap.get_insert_snd] at hget
  by_cases hkeq : k = (who, id)
  · subst hkeq
    simp only [beq_self_eq_true, ↓reduceIte] at hget
    split at hget
    · exact hinv _ _ hget
    · simp only [Option.some.injEq] at hget; subst hget; rfl
  · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hget
    exact hinv k u hget

private theorem seen_preserves_keyed (who : Member) (file : Int64) (size : Option Nat) :
    DbM.Preserves (seen who file size) UploadsKeyed := by
  intro m db hinv
  cases size with
  | none =>
    unfold seen; db_wp; exact hinv
  | some n =>
    unfold seen; db_wp
    have hupd : UploadsKeyed (ShelfDb.uploadsRef.setMap db
        ((ShelfDb.uploadsRef.getMap db).update
          (ShelfDb.uploadsRef.codec.keyOf { owner := who, id := file, size := some (Int64.ofNat n) })
          (fun _ => { owner := who, id := file, size := some (Int64.ofNat n) })).2) := by
      intro k u hget
      simp only [ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_codec,
        ShelfDb.uploadsCodec, uploads.keyOf_eq, TableMap.get_update_snd] at hget
      by_cases hkeq : k = (who, file)
      · subst hkeq
        simp only [beq_self_eq_true, ↓reduceIte] at hget
        cases hg : db.uploads.get (who, file) <;> simp [hg] at hget
        subst hget; rfl
      · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hinv k u hget
    exact ⟨fun _ => hupd, fun _ => hupd⟩

private theorem delete_preserves_keyed (who : Member) (file : Int64) :
    DbM.Preserves (delete who file) UploadsKeyed := by
  intro m db hinv
  unfold delete; db_wp
  have hdel : UploadsKeyed (ShelfDb.uploadsRef.setMap db
      ((ShelfDb.uploadsRef.getMap db).deleteReturning (who, file)).2) := by
    intro k u hget
    simp only [ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_getMap] at hget
    exact hinv k u (TableMap.get_deleteReturning_mem hget)
  exact ⟨fun _ => hdel, fun _ => hdel⟩

/-- **Every upload row stays keyed by `(owner, id)` in SQL** across every command and OAuth state
prune task in `Shelf.spec`. -/
theorem keyed_always (config : Config) :
    (DbM.Semantics.sqlSpec (spec config).alphabet (Db.Sql.State.empty ShelfDb.schema)).Invariant
      (fun w => ∃ db : ShelfDb, DbState.Stores w.db db ∧ UploadsKeyed db) := by
  refine App.Spec.invariant_sql ShelfDb.stores_empty
    (fun _ _ h => by simp [ShelfDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h)
    { commands := fun cmd => ?_, workers := fun _ hw => (by cases hw), prunes := fun p hp => ?_ }
  · cases cmd with
    | begin who => exact begin_preserves_keyed config who
    | seen who file size => exact seen_preserves_keyed who file size
    | delete who file => exact delete_preserves_keyed who file
    | claimOAuthState state expires_ms =>
      intro m db hinv
      unfold spec cmdHandler Auth.Rows.OAuthStates.claim
      db_wp
      exact hinv
  · simp only [spec, List.mem_singleton] at hp
    subst hp
    intro cutoff m db hinv
    unfold Auth.Rows.OAuthStates.pruneTask Auth.Rows.OAuthStates.pruneBefore
    db_wp
    exact hinv

/-- **No route shadowing in Shelf**: every endpoint in `Shelf.router` (including the mounted
`OAuth.subRouter` routes) is pairwise disjoint. -/
theorem router_routesDisjoint (s : Settings) (cfg : OAuth.SignIn.Config) (c : Config) :
    (router s cfg c).routesDisjoint = true := rfl

end Shelf
