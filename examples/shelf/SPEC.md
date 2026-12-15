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
- `Shelf.delete`: commits by `Shelf.delete_removes`, `Shelf.delete_refused`
- `Shelf.prunePending`: commits by `Shelf.prunePending_takes`
- `Shelf.seen`: commits by `Shelf.seen_lists`, `Shelf.seen_missing`, `Shelf.seen_unknown`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shelf.Web.router` (`Shelf/Web.lean`)
  - GET `/` (`home`): login optional
  - GET `/files/:int64` (`upload`): login required
  - POST `/files` (`begin`): login required, CSRF checked
  - POST `/files/:int64/uploaded` (`uploaded`): login required, CSRF checked
  - POST `/files/:int64/delete` (`delete`): login required, CSRF checked
  - POST `/sign-out` (`signOut`): login required, CSRF checked
  - GET `/style.css`, `/upload.js` (`assets`): anonymous
  - GET `/sign-in/:any`: anonymous
  - GET `/sign-in/:any/callback`: anonymous
  - Auth scheme in `Lanes.OAuth.subRouter`: none (no request is logged in)
  - Auth scheme in `Shelf.Web.shelfSub`: `Shelf.Web.shelfAuth`

## 4. Gated theorems (statements, without proofs)
- `Shelf.commands_isolated`: **A command changes only its own member's uploads.** Any `DbM` transaction of a command leaves every upload of a member it is not made as (`ShelfCmd.MadeAs`) as it was; the sign-in's, made as no one, leaves every upload as it was.
  ```lean
  ∀ (config : Shelf.Config) {R : Type} (cmd : Shelf.ShelfCmd R) (m : Lanes.Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : Shelf.ShelfDb} {a : R} {i' : Nat},
    Lanes.Db.DbM.run ((Shelf.cmdHandler config).run cmd) m ids i db = Except.ok (a, db', i') →
      ∀ (k : Shelf.Member × Shelf.FileId),
        ¬cmd.MadeAs k.fst → db'.uploads.get k = db.uploads.get k
  ```
- `Shelf.Web.commands_as_caller`: **Every command the shelf's own routes issue is made as the member signed in.** For any request outside the sign-in (`Routes.signInAt`) that `shelfAuth s` authenticates as `a`, every command `Shelf.Web.router` issues for it, past every answer a store may give a read (`RouteM.Answers`), is made as no one but `a.user` (`ShelfCmd.OnlyAs`): so the member a `begin`, `seen` or `delete` is made as, which `commands_isolated` and `begin_stores` speak of, is the caller, never a member named by the request.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    Lanes.Http.Endpoint.stripPrefix Shelf.Web.Routes.signInAt req.path = none →
      ∀ {a : Lanes.Http.AuthenticatedAs Shelf.Member},
        (Shelf.Web.shelfAuth s).authenticate req = some a →
          Lanes.Http.RouteM.CommandsHold (fun {β} c ↦ Shelf.ShelfCmd.OnlyAs a.user c)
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
- `Shelf.shelfInv_always`: **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads, in SQL.** Every raw database the store reaches, running as SQL any transaction the shelf writes (`writes`: its commands and the prunes of sign-in states and of pending uploads), stores a `ShelfDb` in which an id is one member's, at most `maxFiles` uploads are, and each member holds at most `pendingMax` pending uploads.
  ```lean
  ∀ (config : Shelf.Config), (Shelf.writes config).Always (Shelf.ShelfInv config)
  ```
- `Shelf.shelfInv_served`: **An id is one member's, the shelf holds at most `maxFiles` uploads, and each member at most `pendingMax` pending uploads, through the router.** In every state `Check.Service.model` reaches of any setup from the empty database whose every task is a request through `Web.router` (`route`), the prune of pending uploads, or an outside call (such as a browser's `granted` upload or an outside `put` or `delete`): under every interleaving of their steps, with crashes, store calls failed or not answered that commit late or never, and any answer of the outside or none.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Shelf.Config) (s : Shelf.Web.Settings)
    (signIn : Lanes.OAuth.SignIn.Config)
    (app :
      Lanes.Check.Service.Setup X Shelf.ShelfDb Shelf.ShelfError Shelf.StoreCall
        Shelf.StoreAnswer R D OE),
    app.db = Shelf.ShelfDb.empty →
      (∀ (x : X),
          (∃ observe request, app.task x = Shelf.route config s signIn observe request) ∨
            (∃ cutoff_ms f,
                app.task x =
                  Lanes.Db.Workflow.Of.txn (Shelf.prunePending cutoff_ms) fun o ↦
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
- `Shelf.seen_lists`: **A file the store holds is listed with its size.** When the member's upload is stored under its own key, a `seen` with the size the store gave commits, answers `listed`, and stores that size on the upload, leaving every other upload and the sign-in states as they were.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) (bytes : Shelf.Bytes) {m : Lanes.Moment}
    {db : Shelf.ShelfDb} {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      (u.owner, u.id) = (who, file) →
        Lanes.Db.DbM.wpTotal (Shelf.seen who file (Shelf.Head.stored bytes))
          (fun a db' ↦
            a = Shelf.Seen.listed ∧
              db'.uploads.get (who, file) =
                  some
                    { owner := u.owner, id := u.id, state := Shelf.UploadState.stored bytes,
                      begun_ms := u.begun_ms } ∧
                (∀ (k : Shelf.Member × Shelf.FileId),
                    k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                  db'.oauthStates = db.oauthStates)
          m db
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
- `Shelf.delete_removes`: **A member's upload is taken off the shelf.** A `delete` of an upload the member has commits, answers `deleted`, and removes it, leaving every other upload and the sign-in states as they were.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment} {db : Shelf.ShelfDb}
    {u : Shelf.Upload},
    db.uploads.get (who, file) = some u →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          a = Shelf.Deleted.deleted ∧
            db'.uploads.get (who, file) = none ∧
              (∀ (k : Shelf.Member × Shelf.FileId),
                  k ≠ (who, file) → db'.uploads.get k = db.uploads.get k) ∧
                db'.oauthStates = db.oauthStates)
        m db
  ```
- `Shelf.delete_refused`: **An upload that is not the member's is refused.** A `delete` of an id the member has no upload under commits and answers `refused`, with every upload as it was.
  ```lean
  ∀ (who : Shelf.Member) (file : Shelf.FileId) {m : Lanes.Moment} {db : Shelf.ShelfDb},
    db.uploads.get (who, file) = none →
      Lanes.Db.DbM.wpTotal (Shelf.delete who file)
        (fun a db' ↦
          a = Shelf.Deleted.refused ∧
            ∀ (k : Shelf.ShelfDb.uploadsCodec.KeyType), db'.uploads.get k = db.uploads.get k)
        m db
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
- `Shelf.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and each sub-router's name is its own** (the sign-in's included): what a server checks before it starts, proved.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config),
    (Shelf.Web.router config s signIn).routesDisjoint = true
  ```
- `Shelf.Web.router_enforces_csrf`: **Every state-changing request needs the shelf's origin and its session's form token**: whatever its path, a request of a mutating method that fails `sameOrigin s.origin`, or that carries a member's session but no form token that checks against it (`Auth.checkForm`), is answered without a query, a transaction or a call.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    req.method.isMutating = true →
      (req.sameOrigin s.origin = false ∨
          ∃ who,
            s.session.read s.keys (req.arrived_ms / 1000) req = some who ∧
              ∀ (tok : String),
                ((Shelf.Web.shelfAuth s).csrf Shelf.Member).supplied? req = some tok →
                  Lanes.Auth.checkForm s.keys who.key tok = false) →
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
- `Shelf.Web.router_requires_session`: **Every state-changing request needs a session**: whatever its path, a request of a mutating method whose session cookie seals no member at its arrival (`Settings.session`) is answered without a query, a transaction or a call.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (signIn : Lanes.OAuth.SignIn.Config)
    (req : Lanes.Http.Request),
    req.method.isMutating = true →
      s.session.read s.keys (req.arrived_ms / 1000) req = none →
        Lanes.Db.Workflow.Of.isDone ((Shelf.Web.router config s signIn).decide req) = true
  ```
- `Shelf.Web.home_shows`: **The page shows every file the store holds**: run in `Loopback` on any database, the page's handler for a member ends in a response, not a store fault, and that response is the shelf's page for the member with the files `listed` reads for the member from the database.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (names : Lanes.Http.CsrfNames)
    (db : Shelf.ShelfDb) (me : Lanes.Http.AuthenticatedAs Shelf.Member) (at_s : Nat),
    have lb := Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db;
    ∃ files,
      Lanes.Db.DbM.runQuery (Shelf.listed me.user) lb.moment db = Except.ok files ∧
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
- `Shelf.Web.signedIn_refuses`: **An identity that is not a member gets no session**: signing in as one that `admits` does not admit (with `SHELF_MEMBERS` unset, anyone: `admits_nil`) answers `notMember`, which sets no cookie.
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (who : Lanes.OAuth.Identity)
    (arrived_s : Nat),
    Shelf.admits config.members who = false →
      Shelf.Web.signedIn config s who arrived_s = Shelf.Web.notMember ∧
        (Shelf.Web.notMember.headers.all fun h ↦ h.fst != "set-cookie") = true
  ```
- `Shelf.Web.signedIn_admits`: **A member's sign-in seals the member in the session's cookie**: signing in as an identity `admits` admits sets the session's cookie (`Settings.session`) that seals its member, good for `Config.session_s`, and sends it to the shelf (unless the member is too long for a cookie).
  ```lean
  ∀ (config : Shelf.Config) (s : Shelf.Web.Settings) (who : Lanes.OAuth.Identity)
    (arrived_s : Nat),
    Shelf.admits config.members who = true →
      ∀ {cookie : Lanes.Http.Cookie},
        s.session.make s.keys arrived_s config.session_s.val (Shelf.Web.memberOf who) =
            some cookie →
          Shelf.Web.signedIn config s who arrived_s =
            (Lanes.Http.Response.redirect (Shelf.Web.Routes.home.link ())).setCookie cookie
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
    app.db = Shelf.ShelfDb.empty →
      app.outside = Shelf.objectStore →
        (∀ (x : X),
            (∃ observe request, app.task x = Shelf.route config s signIn observe request) ∨
              (∃ cutoff_ms f,
                  app.task x =
                    Lanes.Db.Workflow.Of.txn (Shelf.prunePending cutoff_ms) fun o ↦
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
- `Shelf.ShelfCmd.MadeAs`: `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim is made as no one. Each command is named, with no default, so one added later is classified when it is written.
  ```lean
  fun {R} x x_1 ↦
    match R, x, x_1 with
    | .(Shelf.Begun), Shelf.ShelfCmd.begin who, m => who = m
    | .(Shelf.Seen), Shelf.ShelfCmd.seen who file head, m => who = m
    | .(Shelf.Deleted), Shelf.ShelfCmd.delete who file, m => who = m
    | .(Bool), Shelf.ShelfCmd.claimOAuthState state expires_ms, x => False
  ```
- `Shelf.ShelfCmd.OnlyAs`: `c` is made as no one but `who`: a `begin`, `seen` or `delete` names `who`, and the sign-in's claim, made as no one, holds of every member.
  ```lean
  fun {R} who c ↦ ∀ (m : Shelf.Member), c.MadeAs m → m = who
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
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
