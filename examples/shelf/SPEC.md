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
- No reached definition of the application is a write transaction.

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shelf.router` (`Shelf/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/upload.js` (`script`): no login required
  - POST `/files` (`begin`): login required
  - POST `/files/:nat/uploaded` (`uploaded`): login required
  - POST `/files/:nat/delete` (`delete`): login required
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

## 5. The application's propositions those statements name
- `Shelf.UploadsKeyed`: Every upload row is stored under its own `(owner, id)` primary key.
  ```lean
  fun db ↦
    ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType) (u : Shelf.ShelfDb.uploadsCodec.RowType),
      Eq (db.uploads.get k) (Option.some u) → Eq { fst := u.owner, snd := u.id } k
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
