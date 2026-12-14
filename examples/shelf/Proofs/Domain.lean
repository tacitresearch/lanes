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
    cases cmd with
    | begin who =>
      unfold cmdHandler begin onShelf
      db_wp
      intro _ id _
      have hne : k ≠ (who, ⟨id⟩) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [beq_eq_false_iff_ne.mpr hne]
    | seen who file head =>
      cases head with
      | missing => unfold cmdHandler seen; db_wp
      | stored bytes =>
        unfold cmdHandler seen TableRef.modify
        db_wp
        have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
        split
        · db_wp
        · rename_i v _
          by_cases hk : ((v.owner, v.id) == (who, file)) = true
          · simp only [hk, ↓reduceIte]
            db_wp
            rw [show (v.owner, v.id) = (who, file) from beq_iff_eq.mp hk]
            simp [TableMap.get_update_snd, beq_eq_false_iff_ne.mpr hne]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte]
            db_wp
    | delete who file =>
      unfold cmdHandler delete
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, ShelfCmd.MadeAs])
      simp [beq_eq_false_iff_ne.mpr hne]
    | claimOAuthState state expires_ms =>
      unfold cmdHandler Auth.Rows.OAuthStates.claim
      db_wp
  exact DbM.wp_sound _ _ _ _ hwp ids i a db' i' h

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

/-- **An upload begun is stored pending, under an id no upload holds.** Below `maxFiles`, a
`begin` either commits, answers the form of the id drawn, which no upload of any member had, so
that the file it names in the store (`Web.objectKey`) is no other upload's, and stores that
upload pending, leaving every other upload and the sign-in states as they were; or it aborts
because the id drawn is taken. -/
theorem begin_stores (config : Config) (who : Member) {m : Moment} {db : ShelfDb}
    (hroom : (shelfOf config db).length < config.maxFiles) :
    (begin config who).wpResult (fun a db' =>
      ∃ id, a = .form id ∧ (∀ k u, db.uploads.get k = some u → u.id ≠ id) ∧
        db'.uploads.get (who, id) = some { owner := who, id, state := .pending } ∧
        (∀ k, k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
        db'.oauthStates = db.oauthStates)
      (fun e => e = .idTaken) m db := by
  unfold begin onShelf
  db_wp
  refine ⟨fun h => absurd hroom (Nat.not_lt.mpr h), fun _ id => ?_⟩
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
      db'.uploads.get (who, file) = some { owner := who, id := file, state := .stored bytes } ∧
      (∀ k, k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
      db'.oauthStates = db.oauthStates) m db := by
  obtain ⟨owner, id, state⟩ := u
  simp only [Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl⟩ := hkey
  unfold seen TableRef.modify
  db_wp
  simp only [hget, beq_self_eq_true, ↓reduceIte]
  db_wp
  simp_all [TableMap.update, TableMap.updateReturning, TableMap.get_upsert]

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
  · unfold seen TableRef.modify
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
  simp_all [TableMap.contains]

/-- **An upload that is not the member's is refused.** A `delete` of an id the member has no
upload under commits and answers `refused`, with every upload as it was. -/
theorem delete_refused (who : Member) (file : FileId) {m : Moment}
    {db : ShelfDb} (hget : db.uploads.get (who, file) = none) :
    (delete who file).wpTotal (fun a db' =>
      a = .refused ∧ ∀ k, db'.uploads.get k = db.uploads.get k) m db := by
  unfold delete
  db_wp
  simp_all [TableMap.contains]

/-- **The shelf lists only files the store holds, and the member's own.** Every upload on the
shelf a member sees is stored, or is the member's. -/
theorem listed_stored (config : Config) (who : Member) (m : Moment) (db : ShelfDb) :
    (listed config who).wpTotal (fun files db' =>
      (∀ u ∈ files, (∃ bytes, u.state = .stored bytes) ∨ u.owner = who) ∧ db' = db) m db := by
  unfold listed onShelf
  db_wp
  intro u hu
  have := (List.mem_filter.mp hu).2
  cases hs : u.state with
  | stored bytes => exact .inl ⟨bytes, rfl⟩
  | pending => exact .inr (by simpa [hs] using this)

/-- **A sign-in state is claimed once.** Claiming a state that is stored commits, answers
`false`, and leaves the database as it was; claiming one that is not answers `true` and stores
it, leaving the uploads as they were. -/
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
  by_cases hc : db.oauthStates.contains state = true <;>
    simp [hc, TableMap.insert]

/-! ## An id is one member's -/

private theorem oneOwner_delete {db : ShelfDb} (h : OneOwner db) (k : Member × FileId) :
    OneOwner { db with uploads := db.uploads.delete k } := fun x hx y hy =>
  h x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1

/-- Storing `r` under `k` keeps an id one member's when every upload of `r`'s id is `r`'s member's. -/
private theorem oneOwner_upsert {db : ShelfDb} (h : OneOwner db) (k : Member × FileId) (r : Upload)
    (hr : ∀ kv ∈ db.uploads.entries, kv.2.id = r.id → kv.2.owner = r.owner) :
    OneOwner { db with uploads := db.uploads.upsert k r } := by
  have hd := oneOwner_delete h k
  intro x hx y hy
  simp only [TableMap.upsert, List.mem_cons] at hx hy
  have hold : ∀ z ∈ (db.uploads.delete k).entries, z ∈ db.uploads.entries :=
    fun z hz => (List.mem_filter.mp hz).1
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact fun _ => rfl
  · exact hr y (hold y hy)
  · exact fun hid => (hr x (hold x hx) hid.symm).symm
  · exact hd x hx y hy

/-- **Every command keeps an id one member's.** -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run OneOwner := by
  intro _ cmd m db hinv
  cases cmd with
  | begin who =>
    unfold cmdHandler begin onShelf
    db_wp
    refine ⟨fun _ => hinv, fun _ id hfree => ?_⟩
    refine oneOwner_upsert hinv _ _ fun kv hkv hid => absurd ?_ hfree
    exact (TableMap.existsWhere_iff _ _).mpr ⟨kv.1, kv.2, (TableMap.get_some_iff_mem _ _ _).mpr hkv,
      by show (kv.2.id == ⟨id⟩) = true; simp [hid]⟩
  | seen who file head =>
    cases head with
    | missing => unfold cmdHandler seen; db_wp; exact hinv
    | stored bytes =>
      unfold cmdHandler seen TableRef.modify
      db_wp
      split
      · db_wp; exact ⟨nofun, fun _ => hinv⟩
      · rename_i v hv
        by_cases hk : ((v.owner, v.id) == (who, file)) = true
        · simp only [hk, ↓reduceIte]
          db_wp
          have hkey : (v.owner, v.id) = (who, file) := beq_iff_eq.mp hk
          rw [hkey]
          simp only [TableMap.update, TableMap.updateReturning, hv, Option.isSome_some]
          have h := oneOwner_upsert hinv (who, file) { v with state := .stored bytes } fun kv hkv hid =>
            hinv ((who, file), v) ((TableMap.get_some_iff_mem _ _ _).mp hv) kv hkv hid
          exact ⟨fun _ => h, fun _ => h⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          db_wp
          exact ⟨nofun, fun _ => hinv⟩
  | delete who file =>
    unfold cmdHandler delete
    db_wp
    have h := oneOwner_delete hinv (who, file)
    exact ⟨fun _ => h, fun _ => h⟩
  | claimOAuthState state expires_ms =>
    unfold cmdHandler Auth.Rows.OAuthStates.claim
    db_wp
    exact hinv

/-- The empty database, which the shelf starts from, has no upload. -/
theorem first_keeps : OneOwner ShelfDb.empty := fun _ h => nomatch h

/-- **An id is one member's, in SQL.** Every raw database the store reaches, running as SQL any
transaction the shelf writes (`writes`: its commands and the prune of sign-in states), stores a
`ShelfDb` in which an id is one member's. -/
theorem oneOwner_always (config : Config) : (writes config).Always OneOwner := by
  refine App.Writes.always ShelfDb.stores_empty first_keeps
    { commands := cmd_preserves config, workers := fun _ hw => (by cases hw), prunes := fun p hp => ?_ }
  simp only [writes, List.mem_singleton] at hp
  subst hp
  intro cutoff m db hinv
  unfold Auth.Rows.OAuthStates.pruneTask Auth.Rows.OAuthStates.pruneBefore
  db_wp
  exact hinv

/-- **An id is one member's, through the router.** In every state `Check.Service.model` reaches
of any setup from the empty database whose every task is a request through `Web.router`
(`route`): under every interleaving of their steps, with crashes, store calls failed or not
answered that commit late or never, and any answer of the outside or none. -/
theorem oneOwner_served {X R D OE : Type} [BEq X] (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config) (app : Service.Setup X ShelfDb ShelfError Unit Head R D OE)
    (hdb : app.db = ShelfDb.empty)
    (htask : ∀ x, ∃ observe request, app.task x = route config s signIn observe request)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun st => OneOwner st.db :=
  Service.invariant app (hdb ▸ first_keeps) (fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact (routes config).task_preserves _ (cmd_preserves config) _) (htaskAt := htaskAt)

end Shelf
