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
- `Shelf.begin`: commits by `Shelf.begin_full`
- `Shelf.delete`: commits by `Shelf.delete_removes`, `Shelf.delete_refused`
- `Shelf.seen`: commits by `Shelf.seen_lists`, `Shelf.seen_unknown`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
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
  - Auth scheme in `Lanes.OAuth.subRouter`: none (no request is logged in)
  - Auth scheme in `Shelf.shelfSub`: `Shelf.shelfAuth`

## 4. Gated theorems (statements, without proofs)
- `Shelf.only_uploader_deletes`: **Only its uploader takes a file off the shelf.** Any `DbM` transaction of a command leaves every upload belonging to a member it is not made as (`ShelfCmd.MadeAs`) untouched; the sign-in's, made as no one, leaves every upload untouched.
  ```lean
  ∀ (config : Shelf.Config) {R : Type} (cmd : Shelf.ShelfCmd R) (m : Lanes.Moment) (ids : Nat → Int64)
    (i : Nat) {db db' : Shelf.ShelfDb} {a : R} {i' : Nat},
    Lanes.Db.DbM.run ((Shelf.cmdHandler config).run cmd) m ids i db = Except.ok (a, db', i') →
      ∀ (k : Shelf.Member × Int64), ¬cmd.MadeAs k.fst → db'.uploads.get k = db.uploads.get k
  ```
- `Shelf.claimOAuthState_preserves_uploads`: Claiming an OAuth callback state touches only `oauthStates` and leaves `uploads` unchanged.
  ```lean
  ∀ (state : String) (expires_ms : Int64) (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : Shelf.ShelfDb} {ok : Bool} {i' : Nat},
    Lanes.Db.DbM.run (Lanes.Auth.Rows.OAuthStates.claim Shelf.ShelfDb.oauthStatesRef state expires_ms)
          m ids i db =
        Except.ok (ok, db', i') →
      db'.uploads = db.uploads
  ```
- `Shelf.keyed_always`: **Every upload row stays keyed by `(owner, id)` in SQL** across every command and OAuth state prune task in `Shelf.writes`.
  ```lean
  ∀ (config : Shelf.Config), (Shelf.writes config).Always Shelf.UploadsKeyed
  ```
- `Shelf.router_routesDisjoint`: **No route shadowing in Shelf**: every endpoint in `Shelf.router` (including the mounted `OAuth.subRouter` routes) is pairwise disjoint.
  ```lean
  ∀ (s : Shelf.Settings) (cfg : Lanes.OAuth.SignIn.Config) (c : Shelf.Config),
    (Shelf.router s cfg c).routesDisjoint = true
  ```
- `Shelf.begin_full`: **A full shelf takes no upload.** With `maxFiles` uploads on the shelf, a `begin` commits, answers `full`, and leaves the database as it was.
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    config.maxFiles ≤ (Shelf.shelfOf config db).length →
      Lanes.Db.DbM.wpTotal (Shelf.begin config who) (fun a db' ↦ a = Shelf.Begun.full ∧ db' = db) m db
  ```
- `Shelf.begin_stores`: **An upload begun is stored unseen, under an id no upload holds.** Below `maxFiles`, a `begin` either commits, answers the form of the id drawn, which no upload of any member had, so that the file it names in the store (`Settings.objectKey`) is no other upload's, and stores that upload with no size, leaving every other upload and the sign-in states as they were; or it aborts because the id drawn is taken.
  ```lean
  ∀ (config : Shelf.Config) (who : Shelf.Member) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    (Shelf.shelfOf config db).length < config.maxFiles →
      Lanes.Db.DbM.wpResult (Shelf.begin config who)
        (fun a db' ↦
          ∃ id,
            a = Shelf.Begun.form id ∧
              (∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType) (u : Shelf.ShelfDb.uploadsCodec.RowType),
                  db.uploads.get k = some u → u.id ≠ id) ∧
                db'.uploads.get (who, id) = some { owner := who, id := id, size := none } ∧
                  (∀ (k : Shelf.Member × Int64),
                      k ≠ (who, id) → db'.uploads.get k = db.uploads.get k) ∧
                    db'.oauthStates = db.oauthStates)
        (fun e ↦ e = Shelf.ShelfError.idTaken) m db
  ```
- `Shelf.seen_lists`: **An upload the store holds is listed with its size.** When the member began the upload, a `seen` with the size the store gave commits, answers `listed`, and stores that size on the upload, leaving every other upload and the sign-in states as they were.
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) (n : Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb}
    {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      Lanes.Db.DbM.wpTotal (Shelf.seen who file (some n))
        (fun a db' ↦
          a = Shelf.Seen.listed ∧
            db'.uploads.get (who, file) =
                some { owner := who, id := file, size := some (Int64.ofNat n) } ∧
              (∀ (k : Shelf.Member × Int64), k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                db'.oauthStates = db.oauthStates)
        m db
  ```
- `Shelf.seen_unknown`: **An upload the member did not begin is not listed.** A `seen` of an id the member has no upload under commits, answers `notSeen`, and leaves the database as it was.
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) (size : Option Nat) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    db.uploads.get (who, file) = none →
      Lanes.Db.DbM.wpTotal (Shelf.seen who file size) (fun a db' ↦ a = Shelf.Seen.notSeen ∧ db' = db)
        m db
  ```
- `Shelf.delete_removes`: **A member's upload is taken off the shelf.** A `delete` of an upload the member has commits, answers `deleted`, and removes it, leaving every other upload and the sign-in states as they were.
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          a = Shelf.Deleted.deleted ∧
            db'.uploads.get (who, file) = none ∧
              (∀ (k : Shelf.Member × Int64), k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                db'.oauthStates = db.oauthStates)
        m db
  ```
- `Shelf.delete_refused`: **An upload that is not the member's is refused.** A `delete` of an id the member has no upload under commits and answers `refused`, with every upload as it was.
  ```lean
  ∀ (who : Shelf.Member) (file : Int64) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    db.uploads.get (who, file) = none →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          a = Shelf.Deleted.refused ∧
            ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType), db'.uploads.get k = db.uploads.get k)
        m db
  ```
- `Shelf.list_seen`: **The shelf lists only uploads the store holds.** Every upload on the shelf a member sees has a size.
  ```lean
  ∀ (config : Shelf.Config) (m : Lanes.Moment) (db : Shelf.ShelfDb),
    Lanes.Db.DbM.wpTotal (Shelf.listed config)
      (fun files db' ↦ (∀ (u : Shelf.Upload), u ∈ files → u.size.isSome = true) ∧ db' = db) m db
  ```
- `Shelf.claimOAuthState_once`: **A sign-in state is claimed once.** Claiming a state that is stored commits, answers `false`, and leaves the database as it was; claiming one that is not answers `true` and stores it.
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
- `Shelf.commands_as_caller`: **Every command the shelf's own routes issue is made as the member signed in.** For any request outside the sign-in (`Routes.signInAt`) that `shelfAuth s` authenticates as `a`, every command `Shelf.router` issues for it is made as no one but `a.user` (`ShelfCmd.OnlyAs`): so the member a `begin`, `seen` or `delete` is made as, which `only_uploader_deletes` and `begin_stores` speak of, is the caller, never a member named by the request.
  ```lean
  ∀ (s : Shelf.Settings) (signIn : Lanes.OAuth.SignIn.Config) (config : Shelf.Config)
    (req : Lanes.Http.Request),
    Lanes.Http.Endpoint.stripPrefix Shelf.Routes.signInAt req.path = none →
      ∀ {a : Lanes.Http.AuthenticatedAs Shelf.Member},
        (Shelf.shelfAuth s).authenticate req = some a →
          Lanes.Http.RouteM.CommandsHold (fun {β} c ↦ Shelf.ShelfCmd.OnlyAs a.user c)
            ((Shelf.router s signIn config).decide req)
  ```

## 5. The propositions those statements name
- `Shelf.ShelfCmd.MadeAs`: `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim is made as no one.
  ```lean
  fun {R} x x_1 ↦
    match R, x, x_1 with
    | .(Shelf.Begun), Shelf.ShelfCmd.begin who, m => who = m
    | .(Shelf.Seen), Shelf.ShelfCmd.seen who file size, m => who = m
    | .(Shelf.Deleted), Shelf.ShelfCmd.delete who file, m => who = m
    | .(Bool), Shelf.ShelfCmd.claimOAuthState state expires_ms, x => False
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Shelf.UploadsKeyed`: Every upload row is stored under its own `(owner, id)` primary key.
  ```lean
  fun db ↦
    ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType) (u : Shelf.ShelfDb.uploadsCodec.RowType),
      db.uploads.get k = some u → (u.owner, u.id) = k
  ```
- `Shelf.shelfOf`: The uploads `onShelf` reads from a database (specification helper).
  ```lean
  fun config db ↦
    (Shelf.ShelfDb.uploadsRef.scanWhereOp Lanes.Db.WhereClause.true_ Lanes.Db.OrderBy.pk
          config.maxFiles).eval
      db
  ```
- `Shelf.ShelfCmd.OnlyAs`: `c` is made as no one but `who`: a `begin`, `seen` or `delete` names `who`, and the sign-in's claim, made as no one, holds of every member.
  ```lean
  fun {R} who c ↦ ∀ (m : Shelf.Member), c.MadeAs m → m = who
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
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
