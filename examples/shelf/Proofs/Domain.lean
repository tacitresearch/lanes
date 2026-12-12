import Lanes.Proofs
import Shelf.Web

/-!
The shelf's per-owner isolation and SQL-level `App.Spec` proofs. Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- The member a request is made as (specification helper). -/
def requestOwner : Request → Member
  | .list who _ | .begin who _ | .seen who .. | .delete who _ => who

/-- **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a request made as
`who` leaves every upload belonging to another member untouched. -/
theorem only_uploader_deletes (config : Config) (r : Request) (m : Moment) (ids : Nat → Int64)
    (i : Nat) {db db' : ShelfDb} {a : Answer} {i' : Nat}
    (h : (exec config r).run m ids i db = .ok (a, db', i'))
    (k : String × Int64) (other : k.1 ≠ requestOwner r) :
    db'.uploads.get k = db.uploads.get k := by
  have hwp : (exec config r).wp (fun _ d => d.uploads.get k = db.uploads.get k) m db := by
    cases r with
    | list who at_s =>
      unfold exec list onShelf
      db_wp
    | begin who at_s =>
      unfold exec onShelf
      db_wp
      intro hlt id
      have hne : k ≠ (who, id) := fun heq => other (by simp [heq, requestOwner])
      simp [ShelfDb.uploadsRef_codec, ShelfDb.uploadsCodec, uploads.keyOf_eq,
        TableMap.get_insert_snd, beq_eq_false_iff_ne.mpr hne]
    | seen who file size =>
      cases size with
      | none =>
        unfold exec
        db_wp
      | some n =>
        unfold exec
        db_wp
        have hne : k ≠ (who, file) := fun heq => other (by simp [heq, requestOwner])
        simp [ShelfDb.uploadsRef_codec, ShelfDb.uploadsCodec, uploads.keyOf_eq,
          TableMap.get_update_snd, beq_eq_false_iff_ne.mpr hne]
    | delete who file =>
      unfold exec
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, requestOwner])
      simp [ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_getMap, beq_eq_false_iff_ne.mpr hne]
  exact DbM.wp_sound _ _ _ _ hwp ids i a db' i' h

/-- Claiming an OAuth callback state touches only `oauthStates` and leaves `uploads` unchanged. -/
theorem claimOAuthState_preserves_uploads (state : String) (expires_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : ShelfDb} {ok : Bool} {i' : Nat}
    (h : (Auth.Rows.OAuthStates.claim (E := String) ShelfDb.oauthStatesRef state expires_ms).run
      m ids i db = .ok (ok, db', i')) :
    db'.uploads = db.uploads := by
  have hwp :
      (Auth.Rows.OAuthStates.claim (E := String) ShelfDb.oauthStatesRef state expires_ms).wp
        (fun _ d => d.uploads = db.uploads) m db := by
    rw [Auth.Rows.OAuthStates.claim, TableRef.wp_insert]
    split <;> rfl
  exact DbM.wp_sound _ _ _ _ hwp ids i ok db' i' h

/-- Every upload row is stored under its own `(owner, id)` primary key. -/
def UploadsKeyed (db : ShelfDb) : Prop :=
  ∀ k u, db.uploads.get k = some u → (u.owner, u.id) = k

private theorem exec_preserves_keyed (config : Config) (r : Request) :
    DbM.Preserves (exec config r) UploadsKeyed := by
  intro m db hinv
  cases r with
  | list who at_s =>
    unfold exec list onShelf
    db_wp
    exact hinv
  | begin who at_s =>
    unfold exec onShelf
    db_wp
    refine ⟨fun _ => hinv, fun _ id _ k u hget => ?_⟩
    simp only [ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_getMap, ShelfDb.uploadsRef_codec,
      ShelfDb.uploadsCodec, uploads.keyOf_eq, TableMap.get_insert_snd] at hget
    by_cases hkeq : k = (who, id)
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte] at hget
      split at hget
      · exact hinv _ _ hget
      · simp only [Option.some.injEq] at hget; subst hget; rfl
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte, ite_self] at hget
      exact hinv k u hget
  | seen who file size =>
    cases size with
    | none =>
      unfold exec; db_wp; exact hinv
    | some n =>
      unfold exec; db_wp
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
  | delete who file =>
    unfold exec; db_wp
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
    | act r => exact exec_preserves_keyed config r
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
