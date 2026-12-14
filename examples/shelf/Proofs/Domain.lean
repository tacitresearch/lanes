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
      unfold cmdHandler begin count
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

/-- Counting every upload counts the shelf. -/
theorem size_eq_count (m : TableMap (Member × FileId) Upload) :
    m.countWhere (fun _ => true) = m.size := by
  simp [TableMap.countWhere, TableMap.size]


/-- **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits,
answers `full`, and leaves the database as it was. -/
theorem begin_full (config : Config) (who : Member) {m : Moment} {db : ShelfDb}
    (hfull : config.maxFiles ≤ db.uploads.size) :
    (begin config who).wpTotal (fun a db' => a = .full ∧ db' = db) m db := by
  unfold begin count
  db_wp
  exact fun h => absurd (by simpa [WhereClause.true_, size_eq_count] using hfull) h

/-- **An upload begun is stored pending, under an id no upload holds.** Below `maxFiles`, a
`begin` either commits, answers the form of the id drawn, which no upload of any member had, so
that the file it names in the store (`Web.objectKey`) is no other upload's, and stores that
upload pending, leaving every other upload and the sign-in states as they were; or it aborts
because the id drawn is taken. -/
theorem begin_stores (config : Config) (who : Member) {m : Moment} {db : ShelfDb}
    (hroom : db.uploads.size < config.maxFiles) :
    (begin config who).wpResult (fun a db' =>
      ∃ id, a = .form id ∧ (∀ k u, db.uploads.get k = some u → u.id ≠ id) ∧
        db'.uploads.get (who, id) = some { owner := who, id, state := .pending, begun_ms := Int64.ofNat m.now_ms } ∧
        (∀ k, k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
        db'.oauthStates = db.oauthStates)
      (fun e => e = .idTaken) m db := by
  unfold begin count
  db_wp
  refine ⟨fun h => absurd hroom (Nat.not_lt.mpr (by simpa [WhereClause.true_, size_eq_count] using h)),
    fun _ id => ?_⟩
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

/-! ## An id is one member's, and the shelf holds at most `maxFiles` -/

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
  simp only [TableMap.upsert, List.mem_cons] at hx hy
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

/-- **Every command keeps an id one member's, and the shelf at most `maxFiles` uploads.** -/
theorem cmd_preserves (config : Config) :
    CmdPreserves (cmdHandler config).run (ShelfInv config) := by
  intro _ cmd m db ⟨hone, hbound⟩
  cases cmd with
  | begin who =>
    unfold cmdHandler begin count
    db_wp
    refine ⟨fun _ => ⟨hone, hbound⟩, fun hroom id hfree => ⟨?_, ?_⟩⟩
    · refine oneOwner_upsert hone _ _ fun kv hkv hid => absurd ?_ hfree
      exact (TableMap.existsWhere_iff _ _).mpr ⟨kv.1, kv.2,
        (TableMap.get_some_iff_mem _ _ _).mpr hkv, by show (kv.2.id == ⟨id⟩) = true; simp [hid]⟩
    · have hup := TableMap.countWhere_upsert_le db.uploads (who, ⟨id⟩)
        { owner := who, id := ⟨id⟩, state := .pending, begun_ms := Int64.ofNat m.now_ms } (fun _ => true)
      simp only [size_eq_count, ↓reduceIte] at hup
      have hlt : db.uploads.size < config.maxFiles := by
        simpa [WhereClause.true_, size_eq_count] using Nat.lt_of_not_le hroom
      exact Nat.le_trans hup hlt
  | seen who file head =>
    cases head with
    | missing => unfold cmdHandler seen; db_wp; exact ⟨hone, hbound⟩
    | stored bytes =>
      unfold cmdHandler seen TableRef.modify
      db_wp
      split
      · db_wp; exact ⟨nofun, fun _ => ⟨hone, hbound⟩⟩
      · rename_i v hv
        by_cases hk : ((v.owner, v.id) == (who, file)) = true
        · simp only [hk, ↓reduceIte]
          db_wp
          have hkey : (v.owner, v.id) = (who, file) := beq_iff_eq.mp hk
          rw [hkey]
          have hle := TableMap.countWhere_update_le db.uploads (who, file)
            (fun _ => { v with state := .stored bytes }) (fun _ => true) (fun _ _ => rfl)
          simp only [TableMap.update, TableMap.updateReturning, hv, Option.isSome_some,
            size_eq_count] at hle ⊢
          have h := oneOwner_upsert hone (who, file) { v with state := .stored bytes } fun kv hkv hid =>
            hone ((who, file), v) ((TableMap.get_some_iff_mem _ _ _).mp hv) kv hkv hid
          exact ⟨fun _ => ⟨h, bounded_le hbound _ hle⟩, fun _ => ⟨h, bounded_le hbound _ hle⟩⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          db_wp
          exact ⟨nofun, fun _ => ⟨hone, hbound⟩⟩
  | delete who file =>
    unfold cmdHandler delete
    db_wp
    have h : ShelfInv config { db with uploads := db.uploads.delete (who, file) } :=
      ⟨oneOwner_sub hone _ fun _ hz => (List.mem_filter.mp hz).1,
        bounded_le hbound _ (size_filter_le _ _ _)⟩
    exact ⟨fun _ => h, fun _ => h⟩
  | claimOAuthState state expires_ms =>
    unfold cmdHandler Auth.Rows.OAuthStates.claim
    db_wp
    exact ⟨hone, hbound⟩

/-- **The prune keeps an id one member's, and the shelf at most `maxFiles` uploads**: it only
takes uploads off. -/
theorem prunePending_preserves (config : Config) (cutoff_ms : Int64) :
    (prunePending cutoff_ms).Preserves (ShelfInv config) := by
  intro m db ⟨hone, hbound⟩
  unfold prunePending
  db_wp
  exact ⟨oneOwner_sub hone _ fun _ hz => (List.mem_filter.mp hz).1,
    bounded_le hbound _ (size_filter_le _ _ _)⟩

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
  simp only [TableMap.deleteWhere, List.mem_filter, WhereClause.and, pending]
  have hlt : (uploads.col.begun_ms.lt cutoff_ms).eval kv.2 = decide (kv.2.begun_ms < cutoff_ms) := rfl
  rw [hlt]
  cases kv.2.state <;> simp

/-- **A pending upload is not pruned while its `uploaded` may still come.** The pruner runs each
prune of `writes` at `now_ms` with the cutoff `now_ms - retention_ms` (`Lanes.Db.IO.Prune`), and
`prunePending` takes off a pending upload begun before the cutoff (`prunePending_takes`). Every
run of `prune.uploads` up to an upload's form's expiry and the grace after it
(`Config.prune_grace_s`) has a cutoff that is not past the time the upload was begun, so it keeps
the upload: an upload begun before its form expired has the grace to reach the store and be
listed. -/
theorem pendingPrune_spares (config : Config) (begun_ms now_ms : Nat)
    (hnow : now_ms ≤ begun_ms + (config.upload_s.val + config.prune_grace_s) * 1000) :
    ∀ p ∈ (writes config).prunes, p.name = "prune.uploads" → now_ms - p.retention_ms ≤ begun_ms := by
  intro p hp hname
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals first
    | (simp only [pendingRetention_ms]; omega)
    | simp [Auth.Rows.OAuthStates.pruneTask] at hname

/-- The empty database, which the shelf starts from, has no upload. -/
theorem first_keeps (config : Config) : ShelfInv config ShelfDb.empty :=
  ⟨(fun _ h => nomatch h), Nat.zero_le _⟩

/-- **An id is one member's, and the shelf holds at most `maxFiles` uploads, in SQL.** Every raw
database the store reaches, running as SQL any transaction the shelf writes (`writes`: its
commands and the prunes of sign-in states and of pending uploads), stores a `ShelfDb` in which an
id is one member's and at most `maxFiles` uploads are. -/
theorem shelfInv_always (config : Config) : (writes config).Always (ShelfInv config) := by
  refine App.Writes.always ShelfDb.stores_empty (first_keeps config)
    { commands := cmd_preserves config, workers := fun _ hw => (by cases hw), prunes := fun p hp => ?_ }
  -- Each prune listed keeps it, whichever are: no step names one by its place in the list.
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals first
    | exact prunePending_preserves config
    | intro cutoff m db hinv
      unfold Auth.Rows.OAuthStates.pruneTask Auth.Rows.OAuthStates.pruneBefore
      db_wp
      exact hinv

/-- **An id is one member's, and the shelf holds at most `maxFiles` uploads, through the
router.** In every state `Check.Service.model` reaches of any setup from the empty database whose
every task is a request through `Web.router` (`route`) or the prune of pending uploads: under
every interleaving of their steps, with crashes, store calls failed or not answered that commit
late or never, and any answer of the outside or none. -/
theorem shelfInv_served {X R D OE : Type} [BEq X] (config : Config) (s : Web.Settings)
    (signIn : OAuth.SignIn.Config) (app : Service.Setup X ShelfDb ShelfError Unit Head R D OE)
    (hdb : app.db = ShelfDb.empty)
    (htask : ∀ x, (∃ observe request, app.task x = route config s signIn observe request) ∨
      ∃ cutoff_ms, ∃ f : Db.Outcome ShelfError Nat → R,
        app.task x = .txn (prunePending cutoff_ms) fun o => .done (f o))
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun st => ShelfInv config st.db :=
  Service.invariant app (hdb ▸ first_keeps config) (fun x => by
    rcases htask x with ⟨observe, request, h⟩ | ⟨cutoff_ms, f, h⟩ <;> rw [h]
    · exact (routes config).task_preserves _ (cmd_preserves config) _
    · exact ⟨prunePending_preserves config cutoff_ms, fun _ => trivial⟩)
    (htaskAt := htaskAt)

end Shelf
