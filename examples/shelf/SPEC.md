# What is proved of `shelf`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- `Shelf.spec` (`Shelf/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- `Shelf.exec`: commits by `Shelf.begin_full`, `Shelf.seen_lists`, `Shelf.seen_unknown`, `Shelf.delete_removes`, `Shelf.delete_refused`, `Shelf.list_seen`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shelf.router` (`Shelf/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/upload.js` (`script`): no login required
  - POST `/files` (`begin`): login required
  - POST `/files/:nat/uploaded` (`uploaded`): login required
  - POST `/files/:nat/delete` (`delete`): login required
  - GET `/style.css` (`assets`): no login required
  - GET `/sign-in/:any`: no login required
  - GET `/sign-in/:any/callback`: no login required
  - Auth scheme in `Shelf.router`: `Shelf.shelfAuth`
  - Auth scheme in `Lanes.OAuth.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Shelf.only_uploader_deletes`: **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a request made as …
  ```lean
  ∀ (config : Shelf.Config) (r : Shelf.Request) (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : Shelf.ShelfDb} {a : Shelf.Answer} {i' : Nat},
    Eq (Lanes.Db.DbM.run (Shelf.exec config r) m ids i db)
        (Except.ok { fst := a, snd := { fst := db', snd := i' } }) →
      ∀ (k : Prod String Int64),
        Ne k.fst (Shelf.requestOwner r) → Eq (db'.uploads.get k) (db.uploads.get k)
  ```
- `Shelf.claimOAuthState_preserves_uploads`: Claiming an OAuth callback state touches only `oauthStates` and leaves `uploads` unchanged.
  ```lean
  ∀ (state : String) (expires_ms : Int64) (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : Shelf.ShelfDb} {ok : Bool} {i' : Nat},
    Eq
        (Lanes.Db.DbM.run
          (Lanes.Auth.Rows.OAuthStates.claim Shelf.ShelfDb.oauthStatesRef state expires_ms) m ids i
          db)
        (Except.ok { fst := ok, snd := { fst := db', snd := i' } }) →
      Eq db'.uploads db.uploads
  ```
- `Shelf.keyed_always`: **Every upload row stays keyed by `(owner, id)` in SQL** across every command and OAuth state …
  ```lean
  ∀ (config : Shelf.Config),
    (Lanes.Db.DbM.Semantics.sqlSpec (Shelf.spec config).alphabet
          (Lanes.Db.Sql.State.empty Shelf.ShelfDb.schema)).Invariant
      fun w ↦ Exists fun db ↦ And (Shelf.instDbStateShelfDb.Stores w.db db) (Shelf.UploadsKeyed db)
  ```
- `Shelf.router_routesDisjoint`: **No route shadowing in Shelf**: every endpoint in `Shelf.router` (including the mounted …
  ```lean
  ∀ (s : Shelf.Settings) (cfg : Lanes.OAuth.SignIn.Config) (c : Shelf.Config),
    Eq (Shelf.router s cfg c).routesDisjoint Bool.true
  ```
- `Shelf.begin_full`: **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits, …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (at_s : Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    instLENat.le config.maxFiles (Shelf.shelfOf config db).length →
      Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.begin who at_s))
        (fun a db' ↦ And (Eq a Shelf.Answer.full) (Eq db' db)) m db
  ```
- `Shelf.begin_stores`: **An upload begun is stored unseen, under a free id.** Below `maxFiles`, a `begin` either …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (at_s : Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    instLTNat.lt (Shelf.shelfOf config db).length config.maxFiles →
      Lanes.Db.DbM.wpResult (Shelf.exec config (Shelf.Request.begin who at_s))
        (fun a db' ↦
          Exists fun id ↦
            And (Eq a (Shelf.Answer.form who id at_s))
              (And (Eq (db.uploads.get { fst := who, snd := id }) Option.none)
                (And
                  (Eq (db'.uploads.get { fst := who, snd := id })
                    (Option.some { owner := who, id := id, size := Option.none }))
                  (And
                    (∀ (k : Prod String Int64),
                      Ne k { fst := who, snd := id } → Eq (db'.uploads.get k) (db.uploads.get k))
                    (Eq db'.oauthStates db.oauthStates)))))
        (fun e ↦ Eq e "the upload's id is taken") m db
  ```
- `Shelf.seen_lists`: **An upload the store holds is listed with its size.** When the member began the upload, a …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (file : Int64) (n : Nat) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    Eq (db.uploads.get { fst := who, snd := file }) (Option.some u) →
      Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.seen who file (Option.some n)))
        (fun a db' ↦
          And (Eq a (Shelf.Answer.listed file))
            (And
              (Eq (db'.uploads.get { fst := who, snd := file })
                (Option.some { owner := who, id := file, size := Option.some (Int64.ofNat n) }))
              (And
                (∀ (k : Prod String Int64),
                  Ne k { fst := who, snd := file } → Eq (db'.uploads.get k) (db.uploads.get k))
                (Eq db'.oauthStates db.oauthStates))))
        m db
  ```
- `Shelf.seen_unknown`: **An upload the member did not begin is not listed.** A `seen` of an id the member has no …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (file : Int64) (size : Option Nat) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    Eq (db.uploads.get { fst := who, snd := file }) Option.none →
      Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.seen who file size))
        (fun a db' ↦ And (Eq a (Shelf.Answer.notSeen file)) (Eq db' db)) m db
  ```
- `Shelf.delete_removes`: **A member's upload is taken off the shelf.** A `delete` of an upload the member has …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb}
    {u : Shelf.Upload},
    Eq (db.uploads.get { fst := who, snd := file }) (Option.some u) →
      Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.delete who file))
        (fun a db' ↦
          And (Eq a (Shelf.Answer.deleted file))
            (And (Eq (db'.uploads.get { fst := who, snd := file }) Option.none)
              (And
                (∀ (k : Prod String Int64),
                  Ne k { fst := who, snd := file } → Eq (db'.uploads.get k) (db.uploads.get k))
                (Eq db'.oauthStates db.oauthStates))))
        m db
  ```
- `Shelf.delete_refused`: **An upload that is not the member's is refused.** A `delete` of an id the member has no …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Eq (db.uploads.get { fst := who, snd := file }) Option.none →
      Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.delete who file))
        (fun a db' ↦
          And (Eq a (Shelf.Answer.refused file))
            (∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType), Eq (db'.uploads.get k) (db.uploads.get k)))
        m db
  ```
- `Shelf.list_seen`: **The shelf lists only uploads the store holds.** A `list` answers the viewer's shelf, and …
  ```lean
  ∀ (config : Shelf.Config) (who : String) (at_s : Nat) (m : Lanes.Moment) (db : Shelf.ShelfDb),
    Lanes.Db.DbM.wpTotal (Shelf.exec config (Shelf.Request.list who at_s))
      (fun a db' ↦
        And
          (Exists fun files ↦
            And (Eq a (Shelf.Answer.shelf who files at_s))
              (∀ (u : Shelf.Upload), List.instMembership.mem files u → Eq u.size.isSome Bool.true))
          (Eq db' db))
      m db
  ```
- `Shelf.claimOAuthState_once`: **A sign-in state is claimed once.** Claiming a state that is stored commits, answers …
  ```lean
  ∀ (config : Shelf.Config) (state : String) (expires_ms : Int64) {m : Lanes.Moment}
    {db : Shelf.ShelfDb},
    Lanes.Db.DbM.wpTotal
      ((Shelf.cmdHandler config).run (Shelf.ShelfCmd.claimOAuthState state expires_ms))
      (fun ok db' ↦
        ite (Eq (db.oauthStates.contains state) Bool.true) (And (Eq ok Bool.false) (Eq db' db))
          (And (Eq ok Bool.true)
            (And
              (Eq (db'.oauthStates.get state)
                (Option.some { state := state, expires_ms := expires_ms }))
              (Eq db'.uploads db.uploads))))
      m db
  ```

## 5. The application's propositions those statements name
- `Shelf.requestOwner`: The member a request is made as (specification helper).
  ```lean
  fun x ↦
    Shelf.requestOwner.match_1 (fun x ↦ Shelf.Member) x (fun who at_s ↦ who) (fun who at_s ↦ who)
      (fun who file size ↦ who) fun who file ↦ who
  ```
- `Shelf.UploadsKeyed`: Every upload row is stored under its own `(owner, id)` primary key.
  ```lean
  fun db ↦
    ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType) (u : Shelf.ShelfDb.uploadsCodec.RowType),
      Eq (db.uploads.get k) (Option.some u) → Eq { fst := u.owner, snd := u.id } k
  ```
- `Shelf.shelfOf`: The uploads `onShelf` reads from a database (specification helper).
  ```lean
  fun config db ↦
    (Shelf.ShelfDb.uploadsRef.scanWhereOp Lanes.Db.WhereClause.true_ Lanes.Db.OrderBy.pk
          config.maxFiles).eval
      db
  ```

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
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
