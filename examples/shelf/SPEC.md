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
- `Shelf.begin`: commits by `Shelf.begin_full`
- `Shelf.delete`: commits by `Shelf.delete_removes`, `Shelf.delete_refused`
- `Shelf.seen`: commits by `Shelf.seen_lists`, `Shelf.seen_unknown`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shelf.router` (`Shelf/Web.lean`)
  - GET `/` (`home`): login optional
  - POST `/files` (`begin`): login required, CSRF checked
  - POST `/files/:int64/uploaded` (`uploaded`): login required, CSRF checked
  - POST `/files/:int64/delete` (`delete`): login required, CSRF checked
  - GET `/style.css`, `/upload.js` (`assets`): no login required
  - GET `/sign-in/:any`: anonymous
  - GET `/sign-in/:any/callback`: anonymous
  - Auth scheme in `Shelf.router`: `Shelf.shelfAuth`
  - Auth scheme in `Lanes.OAuth.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Shelf.only_uploader_deletes`: **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a command leaves …
  ```lean
  ∀ (config : Shelf.Config) {R : Type} (cmd : Shelf.ShelfCmd R) (m : Lanes.Moment) (ids : Nat → Int64)
    (i : Nat) {db db' : Shelf.ShelfDb} {a : R} {i' : Nat},
    Eq (Lanes.Db.DbM.run ((Shelf.cmdHandler config).run cmd) m ids i db)
        (Except.ok { fst := a, snd := { fst := db', snd := i' } }) →
      ∀ (k : Prod Shelf.Member Int64),
        Not (cmd.MadeAs k.fst) → Eq (db'.uploads.get k) (db.uploads.get k)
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
  ∀ (config : Shelf.Config) (who : Shelf.Member) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    instLENat.le config.maxFiles (Shelf.shelfOf config db).length →
      Lanes.Db.DbM.wpTotal (Shelf.begin config who)
        (fun a db' ↦ And (Eq a Shelf.Begun.full) (Eq db' db)) m db
  ```
- `Shelf.begin_stores`: **An upload begun is stored unseen, under a free id.** Below `maxFiles`, a `begin` either …
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    instLTNat.lt (Shelf.shelfOf config db).length config.maxFiles →
      Lanes.Db.DbM.wpResult (Shelf.begin config who)
        (fun a db' ↦
          Exists fun id ↦
            And (Eq a (Shelf.Begun.form id))
              (And (Eq (db.uploads.get { fst := who, snd := id }) Option.none)
                (And
                  (Eq (db'.uploads.get { fst := who, snd := id })
                    (Option.some { owner := who, id := id, size := Option.none }))
                  (And
                    (∀ (k : Prod Shelf.Member Int64),
                      Ne k { fst := who, snd := id } → Eq (db'.uploads.get k) (db.uploads.get k))
                    (Eq db'.oauthStates db.oauthStates)))))
        (fun e ↦ Eq e Shelf.ShelfError.idTaken) m db
  ```
- `Shelf.seen_lists`: **An upload the store holds is listed with its size.** When the member began the upload, a …
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) (n : Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb}
    {u : Shelf.Upload},
    Eq (db.uploads.get { fst := who, snd := file }) (Option.some u) →
      Lanes.Db.DbM.wpTotal (Shelf.seen who file (Option.some n))
        (fun a db' ↦
          And (Eq a Shelf.Seen.listed)
            (And
              (Eq (db'.uploads.get { fst := who, snd := file })
                (Option.some { owner := who, id := file, size := Option.some (Int64.ofNat n) }))
              (And
                (∀ (k : Prod Shelf.Member Int64),
                  Ne k { fst := who, snd := file } → Eq (db'.uploads.get k) (db.uploads.get k))
                (Eq db'.oauthStates db.oauthStates))))
        m db
  ```
- `Shelf.seen_unknown`: **An upload the member did not begin is not listed.** A `seen` of an id the member has no …
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) (size : Option Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Eq (db.uploads.get { fst := who, snd := file }) Option.none →
      Lanes.Db.DbM.wpTotal (Shelf.seen who file size)
        (fun a db' ↦ And (Eq a Shelf.Seen.notSeen) (Eq db' db)) m db
  ```
- `Shelf.delete_removes`: **A member's upload is taken off the shelf.** A `delete` of an upload the member has …
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb} {u : Shelf.Upload},
    Eq (db.uploads.get { fst := who, snd := file }) (Option.some u) →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          And (Eq a Shelf.Deleted.deleted)
            (And (Eq (db'.uploads.get { fst := who, snd := file }) Option.none)
              (And
                (∀ (k : Prod Shelf.Member Int64),
                  Ne k { fst := who, snd := file } → Eq (db'.uploads.get k) (db.uploads.get k))
                (Eq db'.oauthStates db.oauthStates))))
        m db
  ```
- `Shelf.delete_refused`: **An upload that is not the member's is refused.** A `delete` of an id the member has no …
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    Eq (db.uploads.get { fst := who, snd := file }) Option.none →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          And (Eq a Shelf.Deleted.refused)
            (∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType), Eq (db'.uploads.get k) (db.uploads.get k)))
        m db
  ```
- `Shelf.list_seen`: **The shelf lists only uploads the store holds.** Every upload on the shelf a member sees …
  ```lean
  ∀ (config : Shelf.Config) (m : Lanes.Moment) (db : Shelf.ShelfDb),
    Lanes.Db.DbM.wpTotal (Shelf.listed config)
      (fun files db' ↦
        And (∀ (u : Shelf.Upload), List.instMembership.mem files u → Eq u.size.isSome Bool.true)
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
- `Shelf.ShelfCmd.MadeAs`: `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim is …
  ```lean
  fun {R} x x_1 ↦
    Shelf.ShelfCmd.MadeAs.match_1 (fun R x x_2 ↦ Prop) R x x_1 (fun who m ↦ Eq who m)
      (fun who file size m ↦ Eq who m) (fun who file m ↦ Eq who m) fun state expires_ms x ↦ False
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
