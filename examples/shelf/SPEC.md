# What is proved of `shelf`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Shelf.writes` (`Shelf/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Shelf.begin`: commits by `Shelf.begin_full`, `Shelf.begin_tooManyPending`
- `Shelf.closeSession`: commits by `Shelf.closeSession_commits`
- `Shelf.delete`: commits by `Shelf.delete_refused`
- `Shelf.openSession`: commits by `Shelf.openSession_stores`
- `Shelf.prunePending`: commits by `Shelf.prunePending_takes`
- `Shelf.seen`: commits by `Shelf.seen_lists`, `Shelf.seen_refuses_already_stored`, `Shelf.seen_missing`, `Shelf.seen_unknown`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Shelf.Web.router` (`Shelf/Web.lean`)
  - GET `/` (`home`): login optional, cache headers left to handler
  - GET `/files/:int64` (`upload`): login required, cache headers left to handler
  - POST `/files` (`begin`): login required, CSRF checked, cache headers left to handler
  - POST `/files/:int64/uploaded` (`uploaded`): login required, CSRF checked, cache headers left to handler
  - POST `/files/:int64/delete` (`delete`): login required, CSRF checked, cache headers left to handler
  - POST `/sign-out` (`signOut`): login required, CSRF checked, cache headers left to handler
  - GET `/style.css`, `/upload.js` (`assets`): anonymous, cache headers left to handler
  - GET `/sign-in/:any`: anonymous, cache headers left to handler
  - GET `/sign-in/:any/callback`: anonymous, cache headers left to handler
  - Auth scheme in `Lanes.OAuth.subRouter`: none (no request is logged in)
  - Auth scheme in `Shelf.Web.shelfSub`: `Shelf.Web.shelfAuth`
  - Process memory: none

## 4. Gated theorems (statements, without proofs)
- `Shelf.commands_isolated`: **A command changes only its own member's uploads.** Any `DbM` transaction of a command leaves every upload of a member it is not made as (`ShelfCmd.MadeAs`) as it was; the sign-in's, made as no one, leaves every upload as it was.
  ```lean
  ∀ (config : Shelf.Config) {R : Type} (cmd : Shelf.ShelfCmd R) (m : Lanes.Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : Shelf.ShelfDb} {a : R} {i' : Nat},
    Lanes.Db.DbM.run ((Shelf.cmdHandler config).run cmd) m ids i db = Except.ok (a, db', i') →
      ∀ (k : Shelf.Member × Shelf.FileId),
        ¬cmd.MadeAs k.fst → db'.uploads.get k = db.uploads.get k
  ```
- `Shelf.Web.commands_as_caller`: **Every command the shelf's own routes issue is made as the member signed in, and closes no other session.** For any request outside the sign-in (`Routes.signInAt`), every command `Shelf.Web.router` issues for it, past every answer a store may give a read (`RouteM.Answers`), comes from a verified session cookie (`shelfAuth.extract`), is made as no one but that cookie's member (`ShelfCmd.OnlyAs`), and closes no session other than that cookie's (`ShelfCmd.OnlySession`).
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    Lanes.Http.Endpoint.stripPrefix Shelf.Web.Routes.signInAt req.path = none →
      Lanes.Http.RouteM.CommandsHold
        (fun {β} c ↦
          ∃ raw,
            (Shelf.Web.shelfAuth config s).extract req = some raw ∧
              Shelf.ShelfCmd.OnlyAs raw.user.user.member c ∧
                Shelf.ShelfCmd.OnlySession raw.user.user.session c)
        ((Shelf.Web.router config s signIn).decide req)
  ```
- `Shelf.cmd_preserves`: **Every command keeps an id one member's, the shelf at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads.**
  ```lean
  ∀ (config : Shelf.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Shelf.cmdHandler config).run) (Shelf.ShelfInv config)
  ```
- `Shelf.first_keeps`: The empty database, which the shelf starts from, has no upload.
  ```lean
  ∀ (config : Shelf.Config), Shelf.ShelfInv config Shelf.ShelfDb.empty
  ```
- `Shelf.shelfInv_always`: **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads, in SQL.** Every raw database the store reaches, running as SQL any transaction the shelf writes (`writes`: its commands, its S3 delete worker, and the prunes of sign-in states, pending uploads, and expired sessions), stores a `ShelfDb` in which an id is one member's, at most `maxFiles` uploads are, and each member holds at most `pendingMax` pending uploads.
  ```lean
  ∀ (config : Shelf.Config), (Shelf.writes config).Always (Shelf.ShelfInv config)
  ```
- `Shelf.shelfInv_served`: **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads, through the router.** In every state `Check.Service.model` reaches of any setup from a database satisfying `ShelfInv config` whose every task is a request through `Web.router` (`route`), a prune of pending uploads or expired sessions, opening a session (`openSession`), or an outside call (such as a browser's `granted` upload or an outside `put` or `delete`): under every interleaving of their steps, with crashes, store calls failed or not answered that commit late or never, and any answer of the outside or none.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Shelf.Config) (s : Shelf.Web.Settings)
    (signIn : Lanes.OAuth.SignIn.Config)
    (app :
      Lanes.Check.Service.Setup X Shelf.ShelfDb Shelf.ShelfError Shelf.StoreCall
        Shelf.StoreAnswer R D OE),
    Shelf.ShelfInv config app.db →
      (∀ (x : X),
          (∃ observe request, app.task x = Shelf.route config s signIn observe request) ∨
            (∃ cutoff_ms f,
                app.task x =
                  Lanes.Db.Workflow.Of.txn (Shelf.prunePending cutoff_ms) fun o ↦
                    Lanes.Db.Workflow.Of.done (f o)) ∨
              (∃ cutoff_ms f,
                  app.task x =
                    Lanes.Db.Workflow.Of.txn
                      (Lanes.Auth.Rows.Sessions.pruneBefore Shelf.ShelfDb.sessionsRef
                        (cutoff_ms / 1000) ⋯ ⋯ ⋯)
                      fun o ↦ Lanes.Db.Workflow.Of.done (f o)) ∨
                (∃ who at_s f,
                    app.task x =
                      Lanes.Db.Workflow.Of.txn (Shelf.openSession who at_s) fun o ↦
                        Lanes.Db.Workflow.Of.done (f o)) ∨
                  ∃ req deadline_ms f,
                    app.task x =
                      Lanes.Db.Workflow.Of.call req deadline_ms fun reply ↦
                        Lanes.Db.Workflow.Of.done (f reply)) →
        autoParam (app.taskAt = none) Shelf.shelfInv_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun st ↦ Shelf.ShelfInv config st.db
  ```
- `Shelf.begin_full`: **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits, answers `full`, and leaves the database as it was.
  ```lean
  ∀ (maxFiles pendingMax : Shelf.MaxFiles) (who : Shelf.Member) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    maxFiles.val ≤ db.uploads.size →
      Lanes.Db.DbM.wpTotal (Shelf.begin maxFiles pendingMax who)
        (fun a db' ↦ a = Shelf.Begun.full ∧ db' = db) m db
  ```
- `Shelf.begin_tooManyPending`: **A member at `pendingMax` pending uploads cannot begin another.** With room on the shelf and at least `pendingMax` pending uploads of `who`, a `begin` commits, answers `tooManyPending`, and leaves the database as it was.
  ```lean
  ∀ (maxFiles pendingMax : Shelf.MaxFiles) (who : Shelf.Member) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    db.uploads.size < maxFiles.val →
      pendingMax.val ≤ db.uploads.countWhere (Shelf.pendingOf who).eval →
        Lanes.Db.DbM.wpTotal (Shelf.begin maxFiles pendingMax who)
          (fun a db' ↦ a = Shelf.Begun.tooManyPending ∧ db' = db) m db
  ```
- `Shelf.PendingBounded.of_member`: **Every member holds at most `pendingMax` pending uploads**: `PendingBounded` says it for every upload's owner, which covers every member since one with no upload holds `0`.
  ```lean
  ∀ {config : Shelf.Config} {db : Shelf.ShelfDb},
    Shelf.PendingBounded config db →
      ∀ (m : Shelf.Member), db.uploads.countWhere (Shelf.pendingOf m).eval ≤ config.pendingMax.val
  ```
- `Shelf.begin_stores`: **An upload begun is stored pending, under an id no upload holds.** Below `maxFiles` and below `pendingMax` pending uploads of `who`, a `begin` either commits, answers the form of the id drawn, which no upload of any member had, so that the file it names in the store (`Web.objectKey`) is no other upload's, and stores that upload pending, leaving every other upload and the sign-in states as they were; or it aborts because the id drawn is taken.
  ```lean
  ∀ (maxFiles pendingMax : Shelf.MaxFiles) (who : Shelf.Member) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    db.uploads.size < maxFiles.val →
      db.uploads.countWhere (Shelf.pendingOf who).eval < pendingMax.val →
        Lanes.Db.DbM.wpResult (Shelf.begin maxFiles pendingMax who)
          (fun a db' ↦
            ∃ id,
              a = Shelf.Begun.form id ∧
                (∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType)
                    (u : Shelf.ShelfDb.uploadsCodec.RowType),
                    db.uploads.get k = some u → u.id ≠ id) ∧
                  db'.uploads.get (who, id) =
                      some
                        { owner := who, id := id, state := Shelf.UploadState.pending,
                          begun_ms := Int64.ofNat m.now_ms } ∧
                    (∀ (k : Shelf.Member × Shelf.FileId),
                        k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
                      db'.oauthStates = db.oauthStates)
          (fun e ↦ e = Shelf.ShelfError.idTaken) m db
  ```
- `Shelf.seen_lists`: **A file the store holds is listed with its size.** When the member's pending upload is stored under its own key, a `seen` with the size the store gave commits, answers `listed`, and stores that size on the upload, leaving every other upload, the sign-in states, and the delete outbox as they were.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) (bytes : Shelf.Bytes) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      (u.owner, u.id) = (who, file) →
        u.state = Shelf.UploadState.pending →
          Lanes.Db.DbM.wpTotal (Shelf.seen who file (Shelf.Head.stored bytes))
            (fun a db' ↦
              a = Shelf.Seen.listed ∧
                db'.uploads.get (who, file) =
                    some
                      { owner := u.owner, id := u.id, state := Shelf.UploadState.stored bytes,
                        begun_ms := u.begun_ms } ∧
                  (∀ (k : Shelf.Member × Shelf.FileId),
                      k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                    db'.oauthStates = db.oauthStates ∧ db'.deletes = db.deletes)
            m db
  ```
- `Shelf.seen_refuses_already_stored`: **An upload already stored is refused by `seen`.** Once an upload has been recorded with a size, a later `seen` commits, answers `notSeen`, and leaves the database as it was, so a member cannot overwrite size metadata after `seen`.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) (prev : Shelf.Bytes) (head : Shelf.Head)
    {m : Lanes.Moment} {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      u.state = Shelf.UploadState.stored prev →
        Lanes.Db.DbM.wpTotal (Shelf.seen who file head)
          (fun a db' ↦ a = Shelf.Seen.notSeen ∧ db' = db) m db
  ```
- `Shelf.seen_missing`: **A file the store does not hold is not listed.** A `seen` the store answered `missing` commits, answers `notSeen`, and leaves the database as it was.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal (Shelf.seen who file Shelf.Head.missing)
      (fun a db' ↦ a = Shelf.Seen.notSeen ∧ db' = db) m db
  ```
- `Shelf.seen_unknown`: **An upload the member did not begin is not listed.** A `seen` of an id the member has no upload under commits, answers `notSeen`, and leaves the database as it was.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) (head : Shelf.Head) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    db.uploads.get (who, file) = none →
      Lanes.Db.DbM.wpTotal (Shelf.seen who file head)
        (fun a db' ↦ a = Shelf.Seen.notSeen ∧ db' = db) m db
  ```
- `Shelf.delete_removes`: **A member's upload is taken off the shelf.** A `delete` of an upload the member has either commits, answers `deleted`, and removes it (leaving every other upload and the sign-in states as they were), or aborts if the delete queue already holds another job under the same id.
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      Lanes.Db.DbM.wpResult (Shelf.delete config who file)
        (fun a db' ↦
          a = Shelf.Deleted.deleted ∧
            db'.uploads.get (who, file) = none ∧
              (∀ (k : Shelf.Member × Shelf.FileId),
                  k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                db'.oauthStates = db.oauthStates)
        (fun e ↦ e = Shelf.ShelfError.idTaken) m db
  ```
- `Shelf.delete_queues_object_delete`: **Deleting an upload atomically enqueues a pending S3 `DELETE` job decoding to `DeleteJob.mk file` scheduled after form expiry + grace.** When a member deletes their upload, the same transaction removes the upload row and either inserts a pending job at `file.val` that decodes to `DeleteJob.mk file` with `key = deleteKey file` and `due_ms = deleteDueMs config u.begun_ms now_ms`, or finds a job already queued under `deleteKey file` (or aborts with `.idTaken` on a colliding job id).
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      Lanes.Db.DbM.wpResult (Shelf.delete config who file)
        (fun a db' ↦
          a = Shelf.Deleted.deleted ∧
            db'.uploads.get (who, file) = none ∧
              ((∃ row j,
                  db'.deletes.get file.val = some row ∧
                    Shelf.ShelfDb.deletesQueue.decodeJobRow row = some j ∧
                      j = Shelf.deleteJob config u.begun_ms (Int64.ofNat m.now_ms) file ∧
                        j.work = { file := file } ∧
                          j.status = Lanes.Db.Jobs.Status.pending ∧
                            j.key = Shelf.deleteKey file ∧
                              j.due_ms =
                                Shelf.deleteDueMs config u.begun_ms (Int64.ofNat m.now_ms)) ∨
                ∃ id row,
                  db.deletes.get id = some row ∧
                    row.key = Shelf.deleteKey file ∧ db'.deletes = db.deletes))
        (fun e ↦ e = Shelf.ShelfError.idTaken) m db
  ```
- `Shelf.delete_queues_fresh`: **When no delete job is yet queued for `file`, `delete` cannot abort (`fun _ => False`) and atomically enqueues a fresh pending `DeleteJob.mk file` scheduled at `deleteDueMs`.**
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      db.deletes.get file.val = none →
        (∀ (id : Shelf.ShelfDb.deletesCodec.KeyType)
            (row : Shelf.ShelfDb.deletesCodec.RowType),
            db.deletes.get id = some row → row.key ≠ Shelf.deleteKey file) →
          Lanes.Db.DbM.wpResult (Shelf.delete config who file)
            (fun a db' ↦
              a = Shelf.Deleted.deleted ∧
                db'.uploads.get (who, file) = none ∧
                  ∃ row j,
                    db'.deletes.get file.val = some row ∧
                      Shelf.ShelfDb.deletesQueue.decodeJobRow row = some j ∧
                        j.work = { file := file } ∧
                          j.status = Lanes.Db.Jobs.Status.pending ∧
                            j.key = Shelf.deleteKey file ∧
                              j.due_ms = Shelf.deleteDueMs config u.begun_ms (Int64.ofNat m.now_ms))
            (fun x ↦ False) m db
  ```
- `Shelf.delete_refused`: **An upload that is not the member's is refused.** A `delete` of an id the member has no upload under commits and answers `refused`, with every upload and the delete outbox as they were.
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    db.uploads.get (who, file) = none →
      Lanes.Db.DbM.wpTotal (Shelf.delete config who file)
        (fun a db' ↦
          a = Shelf.Deleted.refused ∧
            (∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType), db'.uploads.get k = db.uploads.get k) ∧
              db'.deletes = db.deletes)
        m db
  ```
- `Shelf.cmd_deletes_grew`: **Every web command only grows `ShelfDb.deletesQueue`.** No command of the shelf's router ever drops, rewrites, or tampers with existing jobs or leases in the S3 delete outbox: `delete` only enqueues, and every other command leaves `deletes` unchanged.
  ```lean
  ∀ (config : Shelf.Config) {R : Type} (cmd : Shelf.ShelfCmd R) (m : Lanes.Moment)
    (db : Shelf.ShelfDb),
    Lanes.Db.DbM.wp ((Shelf.cmdHandler config).run cmd)
      (fun x db' ↦ Shelf.ShelfDb.deletesQueue.Grew db db') m db
  ```
- `Shelf.deleteWorker_preserves`: **Every transaction of `deleteWorker` keeps `ShelfInv`**: the delete worker only writes the `deletes` outbox table, leaving `uploads` untouched.
  ```lean
  ∀ (config : Shelf.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Shelf.deleteWorker config).handler.run)
      (Shelf.ShelfInv config)
  ```
- `Shelf.listed_stored`: **The shelf lists only files the store holds, and the member's own.** Every upload on the shelf a member sees is stored, or is the member's.
  ```lean
  ∀ (who : Shelf.Member) (m : Lanes.Moment) (db : Shelf.ShelfDb),
    Lanes.Db.DbM.wpTotal (Shelf.listed who)
      (fun files db' ↦
        (∀ (u : Shelf.Upload),
            u ∈ files → (∃ bytes, u.state = Shelf.UploadState.stored bytes) ∨ u.owner = who) ∧
          db' = db)
      m db
  ```
- `Shelf.claimOAuthState_once`: **A sign-in state is claimed once.** On any database, claiming a state that is stored commits, answers `false`, and leaves the database as it was; claiming one that is not answers `true` and stores it, leaving the uploads as they were.
  ```lean
  ∀ (config : Shelf.Config) (state : String) (expires_ms : Int64) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal
      ((Shelf.cmdHandler config).run (Shelf.ShelfCmd.claimOAuthState state expires_ms))
      (fun ok db' ↦
        if db.oauthStates.contains state = true then ok = false ∧ db' = db
        else
          ok = true ∧
            db'.oauthStates.get state = some { state := state, expires_ms := expires_ms } ∧
              db'.uploads = db.uploads)
      m db
  ```
- `Shelf.openSession_stores`: **Opening a session commits and stores a live row under every fresh id.** For every drawn id not already held in `db.sessions`, `openSession` commits (`DbM.wpTotalFresh`), storing a live session row for `who` at `at_s` and leaving `uploads` and `oauthStates` unchanged.
  ```lean
  ∀ (who : Shelf.Member) (at_s : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.sessions.get id = none) (Shelf.openSession who at_s)
      (fun sid db' ↦
        db.sessions.get sid.val = none ∧
          db'.sessions.get sid.val =
              some { id := sid.val, user := who.key, started_s := at_s, used_s := at_s } ∧
            (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
              db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates)
      m db
  ```
- `Shelf.closeSession_commits`: **Closing a session commits and removes its row**, leaving every other session, upload and sign-in state unchanged.
  ```lean
  ∀ (sid : Shelf.SessionId) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal (Shelf.closeSession sid)
      (fun x db' ↦
        db'.sessions.get sid.val = none ∧
          (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
            db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates)
      m db
  ```
- `Shelf.closeSession_revokes`: **Closing a session immediately revokes it.** After `closeSession sid` commits on `db`, its row is gone from `db'.sessions`, every other session, upload and sign-in state is unchanged, and `Auth.Rows.Sessions.holder` returns `none` for `sid` at any timestamp `at_s`.
  ```lean
  ∀ (config : Shelf.Config) (sid : Shelf.SessionId) (at_s : Int64) (m m' : Lanes.Moment)
    (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shelf.ShelfDb},
    Lanes.Db.DbM.run (Shelf.closeSession sid) m ids i db = Except.ok ((), db', i') →
      db'.sessions.get sid.val = none ∧
        (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
          db'.uploads = db.uploads ∧
            db'.oauthStates = db.oauthStates ∧
              (Lanes.Auth.Rows.Sessions.holder config.sessions Shelf.ShelfDb.sessionsRef sid.val
                      at_s).run
                  m' ids' i₂ db' =
                Except.ok (none, db', i₂)
  ```
- `Shelf.pruneSessions_preserves`: **The session prune keeps `ShelfInv`**: it writes only `sessions`.
  ```lean
  ∀ (config : Shelf.Config) (cutoff_ms : Int64),
    Lanes.Db.DbM.Preserves
      (Lanes.Auth.Rows.Sessions.pruneBefore Shelf.ShelfDb.sessionsRef (cutoff_ms / 1000) ⋯ ⋯ ⋯)
      (Shelf.ShelfInv config)
  ```
- `Shelf.pruneSessions_takes`: **The session prune takes off exactly the sessions begun before `cutoff_ms / 1000`**, leaving uploads and sign-in states unchanged.
  ```lean
  ∀ (cutoff_ms : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal
      (Lanes.Auth.Rows.Sessions.pruneBefore Shelf.ShelfDb.sessionsRef (cutoff_ms / 1000) ⋯ ⋯ ⋯)
      (fun x db' ↦
        (∀ (kv : Shelf.ShelfDb.sessionsCodec.KeyType × Shelf.ShelfDb.sessionsCodec.RowType),
            kv ∈ db'.sessions.entries ↔
              kv ∈ db.sessions.entries ∧ ¬kv.snd.started_s < cutoff_ms / 1000) ∧
          db'.uploads = db.uploads ∧ db'.oauthStates = db.oauthStates)
      m db
  ```
- `Shelf.writes_prunes_sessions`: **Expired sessions are pruned**: `writes` holds the library's prune of the sessions begun before its cutoff (`Auth.Rows.Sessions.pruneTask`), kept `config.session_s`, which the pruner runs (`Lanes.Db.IO.Prune`).
  ```lean
  ∀ (config : Shelf.Config),
    ∃ p,
      p ∈ (Shelf.writes config).prunes ∧
        p.retention_ms = config.session_s.val * 1000 ∧
          ∀ (cutoff_ms : Int64),
            p.run cutoff_ms =
              Lanes.Auth.Rows.Sessions.pruneBefore Shelf.ShelfDb.sessionsRef (cutoff_ms / 1000) ⋯
                ⋯ ⋯
  ```
- `Shelf.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and each sub-router's name is its own** (the sign-in's included): what a server checks before it starts, proved.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config),
    (Shelf.Web.router config s signIn).routesDisjoint = true
  ```
- `Shelf.Web.router_enforces_csrf`: **Every state-changing request needs the shelf's origin and its session's form token**: whatever its path, a request of a mutating method that fails `sameOrigin s.origin`, or that carries a session cookie but no form token that checks against it (`Auth.checkForm`), is answered without a query, a transaction or a call.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    req.method.isMutating = true →
      (req.sameOrigin s.origin = false ∨
          ∃ claim,
            s.session.read s.keys (req.arrived_ms / 1000) req = some claim ∧
              ∀ (tok : String),
                (Shelf.Web.shelfAuth config s).csrf.supplied? req = some tok →
                  Lanes.Auth.checkForm s.keys claim.key tok = false) →
        Lanes.Db.Workflow.Of.isDone ((Shelf.Web.router config s signIn).decide req) = true
  ```
- `Shelf.Web.router_405_on_wrong_method`: **A wrong HTTP method on a route of the shelf's is answered `405 Method Not Allowed`**, naming the methods the path allows, without a query, a transaction or a call: whatever the path, when some route answers it and none with the request's method.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    (Shelf.Web.router config s signIn).allowedMethods req.path ≠ [] →
      ¬req.method ∈ (Shelf.Web.router config s signIn).allowedMethods req.path →
        ∃ resp,
          (Shelf.Web.router config s signIn).decide req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response resp) ∧
            resp.status = 405
  ```
- `Shelf.Web.router_requires_session`: **Every state-changing request needs a session cookie**: whatever its path, a request of a mutating method whose session cookie seals no claim at its arrival (`Settings.session`) is answered without a query, a transaction or a call.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    req.method.isMutating = true →
      s.session.read s.keys (req.arrived_ms / 1000) req = none →
        Lanes.Db.Workflow.Of.isDone ((Shelf.Web.router config s signIn).decide req) = true
  ```
- `Shelf.Web.shelfAuth_session_open`: **Every admitted request has an open, live session row in the database.** Whoever `shelfAuth config s` admits on any route, by a store that may fail or not answer a read (`Loopback.FaultsBy`), is the member and session the request's cookie names, read at the request's arrival time, and that session's row is present in `db.sessions`, belongs to that member, and is live at that time.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings)
    {lb :
      Lanes.Http.Loopback Shelf.ShelfDb Shelf.ShelfError Shelf.ShelfCmd
        Shelf.Web.ShelfCall Shelf.Web.ShelfReply}
    {rule : Lanes.Http.Loopback.FaultRule Shelf.ShelfDb Shelf.ShelfError},
    Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb →
      ∀ (req : Lanes.Http.Request) {me : Lanes.Http.AuthenticatedAs Shelf.Web.SessionUser},
        (Shelf.Web.shelfAuth config s).admittedBy (fun {β} q ↦ lb.runQuery lb.moment lb.db q) req =
            some me →
          ∃ raw,
            (Shelf.Web.shelfAuth config s).extract req = some raw ∧
              me.user = raw.user.user ∧
                raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
                  ∃ r,
                    lb.db.sessions.get me.user.session.val = some r ∧
                      r.user = me.user.member.key ∧
                        Lanes.Auth.Rows.Sessions.SessionRow.live config.sessions r
                            (max raw.user.at_s r.used_s) =
                          true
  ```
- `Shelf.Web.signOut_revokes_cookie`: **Signing out immediately revokes a copied session cookie.** After `closeSession sid` commits on `db` yielding `db'`, `shelfAuth config s` refuses any request `req` whose sealed cookie names `sid`, at any arrival time, even when the cookie itself is still cryptographically valid and unexpired.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (sid : Shelf.SessionId) (m : Lanes.Moment)
    (ids : Nat → Int64) (i i' : Nat) {db db' : Shelf.ShelfDb},
    Lanes.Db.DbM.run (Shelf.closeSession sid) m ids i db = Except.ok ((), db', i') →
      ∀
        {lb :
          Lanes.Http.Loopback Shelf.ShelfDb Shelf.ShelfError Shelf.ShelfCmd
            Shelf.Web.ShelfCall Shelf.Web.ShelfReply}
        {rule : Lanes.Http.Loopback.FaultRule Shelf.ShelfDb Shelf.ShelfError},
        Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb →
          lb.db = db' →
            ∀ (req : Lanes.Http.Request) {claim : Shelf.Web.SessionClaim},
              s.session.read s.keys (req.arrived_ms / 1000) req = some claim →
                claim.session = sid →
                  (Shelf.Web.shelfAuth config s).admittedBy
                      (fun {β} q ↦ lb.runQuery lb.moment lb.db q) req =
                    none
  ```
- `Shelf.Web.signOut_closes_session`: **Signing out closes the caller's session in the database and clears the session cookie.** `signOut` issues `ShelfCmd.closeSession me.user.session` before redirecting home with `s.session.clear`.
  ```lean
  ∀ (s : Shelf.Web.Settings) (req : Lanes.Http.Request)
    (me : Lanes.Http.AuthenticatedAs Shelf.Web.SessionUser),
    ∃ k,
      Lanes.Http.HandlerM.run (Shelf.Web.signOut s req me) =
          Lanes.Db.Workflow.Of.txn (Shelf.ShelfCmd.closeSession me.user.session) k ∧
        k (Lanes.Db.Outcome.ok ()) =
          Lanes.Db.Workflow.Of.done
            (Except.ok
              ((Lanes.Http.Response.redirectFor req Shelf.Web.Routes.home ()).setCookie
                s.session.clear))
  ```
- `Shelf.Web.home_shows`: **The page shows every file the store holds**: run in `Loopback` on any database, the page's handler for a member ends in a response, not a store fault, and that response is the shelf's page for the member with the files `listed` reads for the member from the database.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (names : Lanes.Http.CsrfNames)
    (db : Shelf.ShelfDb) (me : Lanes.Http.AuthenticatedAs Shelf.Web.SessionUser) (at_s : Nat),
    have lb :=
      Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db
        (Lanes.Mem.held Lanes.Rpc.Fake.unanswered) Lanes.Mem.Kept.none;
    ∃ files,
      Lanes.Db.DbM.runQuery (Shelf.listed me.user.member) lb.moment db = Except.ok files ∧
        (lb.runProgram
              (Lanes.Http.HandlerM.run (Shelf.Web.home config s names (some me) at_s))).snd =
          Except.ok (Shelf.Web.page (Shelf.Web.ShelfPage config s names me files at_s)).noStore
  ```
- `Shelf.prunePending_preserves`: **The prune keeps an id one member's, the shelf at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads**: it only takes uploads off.
  ```lean
  ∀ (config : Shelf.Config) (cutoff_ms : Int64),
    Lanes.Db.DbM.Preserves (Shelf.prunePending cutoff_ms) (Shelf.ShelfInv config)
  ```
- `Shelf.prunePending_takes`: **The prune takes off exactly the pending uploads begun before its cutoff**: an upload stays when its file is stored, or when it was begun at the cutoff or after; the sign-in states stay.
  ```lean
  ∀ (cutoff_ms : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal (Shelf.prunePending cutoff_ms)
      (fun x db' ↦
        (∀ (kv : Shelf.ShelfDb.uploadsCodec.KeyType × Shelf.ShelfDb.uploadsCodec.RowType),
            kv ∈ db'.uploads.entries ↔
              kv ∈ db.uploads.entries ∧
                ¬(kv.snd.state = Shelf.UploadState.pending ∧ kv.snd.begun_ms < cutoff_ms)) ∧
          db'.oauthStates = db.oauthStates)
      m db
  ```
- `Shelf.pendingPrune_spares`: **A pending upload is not pruned while its `uploaded` may still come.** The pruner runs each prune of `writes` at `now_ms` with the cutoff `now_ms - retention_ms` (`Lanes.Db.IO.Prune`). Every such run up to an upload's form's expiry and the grace after it (`Config.upload_s`, `Config.prune_grace_s`) leaves the upload as it was, whichever prune it is: an upload begun before its form expired has the grace to reach the store and be listed.
  ```lean
  ∀ (config : Shelf.Config) {k : Shelf.Member × Shelf.FileId} {u : Shelf.Upload}
    {db : Shelf.ShelfDb} (m : Lanes.Moment) (begun_ms now_ms : Nat),
    db.uploads.get k = some u →
      u.begun_ms = Int64.ofNat begun_ms →
        begun_ms < 2 ^ 63 →
          now_ms ≤ begun_ms + (config.upload_s.val + config.prune_grace_s.val) * 1000 →
            ∀ (p : Lanes.Db.PruneTask Shelf.ShelfDb Shelf.ShelfError),
              p ∈ (Shelf.writes config).prunes →
                Lanes.Db.DbM.wpTotal (p.run (Int64.ofNat (now_ms - p.retention_ms)))
                  (fun x db' ↦ db'.uploads.get k = db.uploads.get k) m db
  ```
- `Shelf.admits_iff`: **Who is a member**: an identity whose provider verified its email address, which an entry of `members` admits (`Admit.admits`), and no other.
  ```lean
  ∀ (members : List Shelf.Admit) (who : Lanes.OAuth.Identity),
    Shelf.admits members who = true ↔
      who.emailVerified = true ∧
        ∃ email, who.email = some email ∧ ∃ a, a ∈ members ∧ a.admits who email = true
  ```
- `Shelf.admits_nil`: **With no entry, no one is a member**: the shelf `setup` reads with `SHELF_MEMBERS` unset lets no one in.
  ```lean
  ∀ (who : Lanes.OAuth.Identity), Shelf.admits [] who = false
  ```
- `Shelf.Web.memberOf_inj`: **One member is one identity**: two identities are one member only when both their issuers and their subjects are equal, so one provider's user never signs in as another's of the same subject.
  ```lean
  ∀ (a b : Lanes.OAuth.Identity),
    Shelf.Web.memberOf a = Shelf.Web.memberOf b ↔ a.issuer = b.issuer ∧ a.subject = b.subject
  ```
- `Shelf.Web.signedIn_refuses`: **An identity that is not a member gets no session**: signing in as one that `admits` does not admit (with `SHELF_MEMBERS` unset, anyone: `admits_nil`) writes no session row and answers `notMember`, which sets no cookie.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (who : Lanes.OAuth.Identity)
    (arrived_s : Nat),
    Shelf.admits config.members who = false →
      Lanes.Http.HandlerM.run (Shelf.Web.signedIn config s who arrived_s) =
          Lanes.Db.Workflow.Of.done (Except.ok Shelf.Web.notMember) ∧
        (Shelf.Web.notMember.headers.all fun h ↦ h.fst != "set-cookie") = true
  ```
- `Shelf.Web.signedIn_admits`: **A member's sign-in opens a session row and seals its id and member in the cookie**: signing in as an identity `admits` admits issues `ShelfCmd.openSession` for that member at `arrived_s`, and when it commits with `sid`, sets the session's cookie (`Settings.session`) sealing `sid` and the member for `Config.session_s`, and sends them to the shelf.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (who : Lanes.OAuth.Identity)
    (arrived_s : Nat),
    Shelf.admits config.members who = true →
      ∃ k,
        Lanes.Http.HandlerM.run (Shelf.Web.signedIn config s who arrived_s) =
            Lanes.Db.Workflow.Of.txn
              (Shelf.ShelfCmd.openSession (Shelf.Web.memberOf who) (Int64.ofNat arrived_s)) k ∧
          ∀ (sid : Shelf.SessionId) (cookie : Lanes.Http.Cookie),
            s.session.make s.keys arrived_s config.session_s.val
                  { session := sid, member := Shelf.Web.memberOf who } =
                some cookie →
              k (Lanes.Db.Outcome.ok sid) =
                Lanes.Db.Workflow.Of.done
                  (Except.ok
                    ((Lanes.Http.Response.redirect (Shelf.Web.Routes.home.link ())).setCookie
                      cookie))
  ```
- `Shelf.claimOAuthState_replay`: **A claimed state is refused on every later claim**: the library's `Auth.Rows.OAuthStates.claim_once` on the shelf's table. A claim that answers `true` found the state unclaimed and stored it, and any claim of it after that answers `false` and changes nothing.
  ```lean
  ∀ (config : Shelf.Config) (state : String) (expires_ms expires_ms' : Int64) (m m' : Lanes.Moment)
    (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shelf.ShelfDb},
    Lanes.Db.DbM.run
          ((Shelf.cmdHandler config).run (Shelf.ShelfCmd.claimOAuthState state expires_ms)) m
          ids i db =
        Except.ok (true, db', i') →
      db.oauthStates.contains state = false ∧
        db'.oauthStates.get state = some { state := state, expires_ms := expires_ms } ∧
          Lanes.Db.DbM.run
              ((Shelf.cmdHandler config).run (Shelf.ShelfCmd.claimOAuthState state expires_ms'))
              m' ids' i₂ db' =
            Except.ok (false, db', i₂)
  ```
- `Shelf.domain_needs_attestation`: **A domain entry trusts only the domain's own accounts**: it admits an address only at that domain, and only from an account its provider says the domain administers (`hostedDomain`), so a personal account that kept a verified work address is not admitted, nor is any account of a provider that attests no domain.
  ```lean
  ∀ (domain : String) (who : Lanes.OAuth.Identity) (email : String),
    (Shelf.Admit.domain domain).admits who email = true →
      Option.map (fun x ↦ x.toLower) who.hostedDomain = some domain ∧
        Shelf.atDomain email domain = true
  ```
- `Shelf.writes_prunes_pending`: **Pending uploads are pruned**: `writes` holds the prune of pending uploads (`prunePending`), kept `pendingRetention_ms`, which the pruner runs (`Lanes.Db.IO.Prune`).
  ```lean
  ∀ (config : Shelf.Config),
    ∃ p,
      p ∈ (Shelf.writes config).prunes ∧
        p.retention_ms = Shelf.pendingRetention_ms config ∧ p.run = Shelf.prunePending
  ```
- `Shelf.listed_held_sent`: **Every upload recorded with a size was answered present by a `head`, so a `put` was sent under its key.** In every state `Check.Service.model` reaches of any setup from the empty database against `objectStore` (`Outside.ObjectStore.server`) whose every task is a request through `Web.router` (`route`), the prune of pending uploads, or an outside call (a browser's `granted` upload, or an outside `put` or `delete`): under every interleaving of their steps, with crashes, restarts, database crashes, store calls failed or not answered that commit late or never, and outside calls refused or unanswered: every upload stored with a size has its object key in `st.outside.held` (a `head` answered `present`), and by `Outside.ObjectStore.HeldSent` some put was sent under that key (`st.outside.sent`). The stronger claim that the object is still in the bucket is false: an outside `delete` may remove it after `head`.
  ```lean
  ∀ {X R : Type} [inst : BEq X] [LawfulBEq X] (config : Shelf.Config) (s : Shelf.Web.Settings)
    (signIn : Lanes.OAuth.SignIn.Config)
    (app :
      Lanes.Check.Service.Setup X Shelf.ShelfDb Shelf.ShelfError Shelf.StoreCall
        Shelf.StoreAnswer R Shelf.StoreState Empty),
    app.db.uploads = Lanes.Db.TableMap.empty →
      app.outside = Shelf.objectStore →
        (∀ (x : X),
            (∃ observe request, app.task x = Shelf.route config s signIn observe request) ∨
              (∃ cutoff_ms f,
                  app.task x =
                    Lanes.Db.Workflow.Of.txn (Shelf.prunePending cutoff_ms) fun o ↦
                      Lanes.Db.Workflow.Of.done (f o)) ∨
                (∃ cutoff_ms f,
                    app.task x =
                      Lanes.Db.Workflow.Of.txn
                        (Lanes.Auth.Rows.Sessions.pruneBefore Shelf.ShelfDb.sessionsRef
                          (cutoff_ms / 1000) ⋯ ⋯ ⋯)
                        fun o ↦ Lanes.Db.Workflow.Of.done (f o)) ∨
                  (∃ who at_s f,
                      app.task x =
                        Lanes.Db.Workflow.Of.txn (Shelf.openSession who at_s) fun o ↦
                          Lanes.Db.Workflow.Of.done (f o)) ∨
                    ∃ req deadline_ms f,
                      app.task x =
                        Lanes.Db.Workflow.Of.call req deadline_ms fun reply ↦
                          Lanes.Db.Workflow.Of.done (f reply)) →
          autoParam (app.taskAt = none) Shelf.listed_held_sent._auto_1 →
            (Lanes.Check.Service.model app).toSpec.Invariant fun st ↦
              Lanes.Outside.ObjectStore.HeldSent st.outside ∧
                ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType)
                  (u : Shelf.ShelfDb.uploadsCodec.RowType),
                  st.db.uploads.get k = some u →
                    ∀ (bytes : Shelf.Bytes),
                      u.state = Shelf.UploadState.stored bytes →
                        Shelf.Web.objectKey u.id ∈ st.outside.held ∧
                          ∃ v, (Shelf.Web.objectKey u.id, v) ∈ st.outside.sent
  ```

## 5. The propositions those statements name
- `Shelf.ShelfCmd.MadeAs`: `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim and session commands are made as no one (they write no upload). Each command is named, with no default, so one added later is classified when it is written.
  ```lean
  fun {R} x x_1 ↦
    match R, x, x_1 with
    | .(Shelf.Begun), Shelf.ShelfCmd.begin who, m => who = m
    | .(Shelf.Seen), Shelf.ShelfCmd.seen who file head, m => who = m
    | .(Shelf.Deleted), Shelf.ShelfCmd.delete who file, m => who = m
    | .(Bool), Shelf.ShelfCmd.claimOAuthState state expires_ms, x => False
    | .(Shelf.SessionId), Shelf.ShelfCmd.openSession who at_s, x => False
    | .(Unit), Shelf.ShelfCmd.closeSession sid, x => False
  ```
- `Shelf.ShelfCmd.OnlyAs`: `c` is made as no one but `who`: a `begin`, `seen` or `delete` names `who`, and commands that write no upload (`claimOAuthState`, `openSession`, `closeSession`) hold of every member.
  ```lean
  fun {R} who c ↦ ∀ (m : Shelf.Member), c.MadeAs m → m = who
  ```
- `Shelf.ShelfCmd.OnlySession`: `c` closes no session other than `sid`: `closeSession` names `sid`, and every other command closes no session.
  ```lean
  fun {R} sid x ↦
    match R, x with
    | .(Unit), Shelf.ShelfCmd.closeSession s => s = sid
    | R, x => True
  ```
- `Shelf.ShelfInv`: What every write of the shelf keeps: an id is one member's, the shelf holds at most `maxFiles` uploads, and each member holds at most `pendingMax` pending uploads.
  ```lean
  fun config db ↦ Shelf.OneOwner db ∧ Shelf.Bounded config db ∧ Shelf.PendingBounded config db
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Shelf.PendingBounded`: **Each member holds at most `pendingMax` pending uploads.**
  ```lean
  fun config db ↦
    Lanes.Db.TableMap.Every
      (fun u ↦ db.uploads.countWhere (Shelf.pendingOf u.owner).eval ≤ config.pendingMax.val)
      db.uploads
  ```
- `Shelf.deleteJob`: The outbox job `delete` enqueues for `file` begun at `begun_ms` and deleted at `now_ms`.
  ```lean
  fun config begun_ms now_ms file ↦
    { id := file.val, key := Shelf.deleteKey file, work := { file := file },
      due_ms := Shelf.deleteDueMs config begun_ms now_ms, status := Lanes.Db.Jobs.Status.pending,
      attempts := 0, lease := 0, created_at_ms := now_ms }
  ```
- `Shelf.OneOwner`: **An id is one member's.** Two uploads of one id are of one member: the id names a file in the store all members share, so no member's upload names another's file.
  ```lean
  fun db ↦
    Lanes.Db.TableMap.Every
      (fun u ↦ Lanes.Db.TableMap.Every (fun u' ↦ u'.id = u.id → u'.owner = u.owner) db.uploads)
      db.uploads
  ```
- `Shelf.Bounded`: **The shelf holds at most `maxFiles` uploads**, begun or stored.
  ```lean
  fun config db ↦ db.uploads.size ≤ config.maxFiles.val
  ```

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- The signature check
- Authenticated encryption
- SQLite's binding
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- The sign-in's IO
- What the server tells its operators
- The HTTP client adapter's handler
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- Signature Version 4's IO
- The PostgreSQL client's IO
- The typed store's driver
- SQLite as a store
- The S3 client's IO
- Shared application configuration and public GET snapshots
- The HTTP wire format
- The template macro
- SQL compilation
