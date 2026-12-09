/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import LanesTests.Shelf.Files

/-!
The shelf's theorem, and its axiom gate. Nothing executable imports this file.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a request made as
`who` leaves every upload belonging to another member untouched. -/
theorem only_uploader_deletes (config : Config) (r : Request) (m : Moment) (ids : Nat → Int64)
    (i : Nat) {db db' : ShelfDb} {a : Answer} {i' : Nat}
    (h : (exec config r).run m ids i db = .ok (a, db', i'))
    (k : String × Int64) (other : k.1 ≠ r.who) :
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
      have hne : k ≠ (who, id) := fun heq => other (by simp [heq, Request.who])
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
        have hne : k ≠ (who, file) := fun heq => other (by simp [heq, Request.who])
        simp [ShelfDb.uploadsRef_codec, ShelfDb.uploadsCodec, uploads.keyOf_eq,
          TableMap.get_update_snd, beq_eq_false_iff_ne.mpr hne]
    | delete who file =>
      unfold exec
      db_wp
      have hne : k ≠ (who, file) := fun heq => other (by simp [heq, Request.who])
      simp [ShelfDb.uploadsRef_setMap, ShelfDb.uploadsRef_getMap, beq_eq_false_iff_ne.mpr hne]
  exact DbM.wp_sound _ _ _ _ hwp ids i a db' i' h

/-- Claiming an OAuth callback state touches only `oauthStates` and leaves `uploads` unchanged. -/
theorem claimOAuthState_preserves_uploads (state : String) (expires_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : ShelfDb} {ok : Bool} {i' : Nat}
    (h : (Auth.Rows.OAuthStates.claimM (E := String) ShelfDb.oauthStatesRef state expires_ms).run
      m ids i db = .ok (ok, db', i')) :
    db'.uploads = db.uploads := by
  have hwp :
      (Auth.Rows.OAuthStates.claimM (E := String) ShelfDb.oauthStatesRef state expires_ms).wp
        (fun _ d => d.uploads = db.uploads) m db := by
    rw [Auth.Rows.OAuthStates.claimM, TableRef.wp_insert]
    split <;> rfl
  exact DbM.wp_sound _ _ _ _ hwp ids i ok db' i' h

end Shelf

/-- info: 'Shelf.only_uploader_deletes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.only_uploader_deletes
