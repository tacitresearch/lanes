# What is proved of `rookery`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Rookery.writes` (`Rookery/Domain/Commands.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Rookery.apiTxn`: commits by `Rookery.api_post_commits`, `Rookery.api_follow_commits`, `Rookery.api_delete_commits`, `Rookery.api_unfollow_commits`
- `Rookery.logInTxn`: commits by `Rookery.logIn_commits`
- `Rookery.logOutTxn`: commits by `Rookery.logOut_commits`
- `Rookery.newTokenTxn`: commits by `Rookery.newToken_commits`
- `Rookery.signUpTxn`: commits by `Rookery.signUp_commits`
- `Rookery.webActTxn`: commits by `Rookery.webAct_post_commits`, `Rookery.webAct_follow_commits`, `Rookery.webAct_delete_commits`, `Rookery.webAct_unfollow_commits`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Rookery.Web.router` (`Rookery/Web/Router.lean`)
  - GET `/style.css` (`assets`): anonymous
  - GET `/` (`home`): login optional
  - GET `/login` (`login-page`): login optional
  - POST `/signup` (`signup`): login optional, CSRF checked
  - POST `/login` (`login`): login optional, CSRF checked
  - POST `/logout` (`logout`): login required, CSRF checked
  - POST `/token` (`token`): login required, CSRF checked
  - GET `/timeline` (`timeline`): login required
  - POST `/post` (`post`): login required, CSRF checked
  - POST `/delete` (`delete`): login required, CSRF checked
  - POST `/follow` (`follow`): login required, CSRF checked
  - POST `/unfollow` (`unfollow`): login required, CSRF checked
  - GET `/u/:any` (`profile`): login optional
  - GET `/u/:any/posts` (`profile-posts`): anonymous
  - GET `/api/timeline` (`api-timeline`): login required
  - POST `/api/post` (`api-post`): login required, CSRF check off
  - POST `/api/delete` (`api-delete`): login required, CSRF check off
  - POST `/api/follow` (`api-follow`): login required, CSRF check off
  - POST `/api/unfollow` (`api-unfollow`): login required, CSRF check off
  - GET `/api/u/:any` (`api-profile`): anonymous
  - Auth scheme in `Rookery.Web.apiSubRouter`: `Rookery.Web.apiAuthScheme`
  - Auth scheme in `Rookery.Web.browserSubRouter`: `Rookery.Web.browserAuth`

## 4. Gated theorems (statements, without proofs)
- `Rookery.others_kept`: A command that commits leaves every other account's rows as they were.
  ```lean
  ∀ (config : Rookery.Config) {β : Type} (c : Rookery.Cmd β) (m : Lanes.Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : Rookery.RookeryDb} {r : β},
    Rookery.Valid config db →
      Lanes.Db.DbM.run ((Rookery.cmdHandler config).run c) m ids i db = Except.ok (r, db', i') →
        Rookery.SameOthers c.name.val db db'
  ```
- `Rookery.valid_service`: **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that are requests through `Web.router`, whatever the requests and whatever salts `randomBytes` draws: no window holds more than `maxPerWindow` posts, no account more than `maxFailures` failed log-ins, and every post and follow names members. Every interleaving of the tasks' steps is a run, with crashes, store calls failed or not answered that commit late or never, and moves of the clock.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X]
    (app : Lanes.Check.Service.Setup X Rookery.RookeryDb Rookery.RookeryError Unit Unit R D OE)
    (config : Rookery.Config) (settings : Rookery.Web.Settings),
    Rookery.Valid config app.db →
      (∀ (x : X),
          ∃ observe request draws, app.task x = Rookery.route config settings observe request draws) →
        autoParam (app.taskAt = none) Rookery.valid_service._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Rookery.Valid config s.db
  ```
- `Rookery.bounded_always`: Bounds across all runs: `WindowsWithin` and `FailuresBounded`.
  ```lean
  ∀ (config : Rookery.Config),
    (Lanes.Db.DbM.Semantics.spec (Rookery.cmdHandler config) Rookery.RookeryDb.empty).Invariant
      fun w ↦ Rookery.Bounded config w.db
  ```
- `Rookery.valid_always`: All-runs domain validity across `DbM.Semantics.spec`.
  ```lean
  ∀ (config : Rookery.Config),
    (Lanes.Db.DbM.Semantics.spec (Rookery.cmdHandler config) Rookery.RookeryDb.empty).Invariant
      fun w ↦ Rookery.Valid config w.db
  ```
- `Rookery.postsForeignKey_always`: Foreign-key invariant (`posts → members`): every post's author exists in `members`.
  ```lean
  ∀ (config : Rookery.Config),
    (Lanes.Db.DbM.Semantics.spec (Rookery.cmdHandler config) Rookery.RookeryDb.empty).Invariant
      fun w ↦ Rookery.PostsForeignKey w.db
  ```
- `Rookery.followsForeignKey_always`: Foreign-key invariant (`follows → members`): both endpoints of every follow edge exist in `members`.
  ```lean
  ∀ (config : Rookery.Config),
    (Lanes.Db.DbM.Semantics.spec (Rookery.cmdHandler config) Rookery.RookeryDb.empty).Invariant
      fun w ↦ Rookery.FollowsForeignKey w.db
  ```
- `Rookery.social_invariant_sql`: Every raw database the store reaches, running as SQL every transaction rookery writes with (`writes`), stores a `Valid` `RookeryDb`.
  ```lean
  ∀ (config : Rookery.Config), (Rookery.writes config).Always (Rookery.Valid config)
  ```
- `Rookery.logIn_against`: Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (checked : Rookery.Checked)
    (m : Lanes.Moment) (ids : Nat → Int64) (i i' : Nat) {db db' : Rookery.RookeryDb}
    {r : Rookery.LogInResult},
    Lanes.Db.DbM.run (Rookery.logInTxn config at_s n checked) m ids i db = Except.ok (r, db', i') →
      Option.map (fun x ↦ x.hash) (db.members.get n) = checked.stored
  ```
- `Rookery.logInAgainst_current`: **A stale check opens no session.** Whatever the log-in route commits once it has read the stored hash, as the endpoint runs it under any error formatter, it commits on a database where the member's hash is still the one read: the one the password was checked against.
  ```lean
  ∀ {R : Type} (config : Rookery.Config) (draws : List ByteArray)
    (ctx : Lanes.Http.Ctx Rookery.Web.AppEnv) (csrf : Option String) (name : Rookery.Name)
    (password : String) (stored : Option String) (observe : Lanes.Http.Response → R)
    (formatError : Lanes.Http.Request → Nat → String → Lanes.Http.Response),
    Lanes.Check.Service.NoCalls
      (fun {x} t ↦
        ∀ (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) (db : Rookery.RookeryDb) (r : x)
          (db' : Rookery.RookeryDb) (i' : Nat),
          Lanes.Db.DbM.run t m ids i db = Except.ok (r, db', i') →
            Option.map (fun x ↦ x.hash) (db.members.get name.val) = stored)
      ((Rookery.routes config draws).task observe
        (Lanes.Http.HandlerM.answer formatError ctx.request
          (Rookery.Web.logInAgainst ctx csrf name password stored)))
  ```
- `Rookery.signUp_stores_hash`: **A password is hashed before it is stored.** Whatever the sign-up handler commits, as the endpoint runs it under any error formatter, each member row it adds or changes holds the Argon2id encoding of the request's password under the drawn salt.
  ```lean
  ∀ {R : Type} (config : Rookery.Config) (draws : List ByteArray)
    (ctx : Lanes.Http.Ctx Rookery.Web.AppEnv) (csrf : Option String)
    (observe : Lanes.Http.Response → R)
    (formatError : Lanes.Http.Request → Nat → String → Lanes.Http.Response),
    have salt := (Lanes.Check.Service.Routes.drawNext 16 draws).fst;
    Lanes.Check.Service.NoCalls
      (fun {x} t ↦
        ∀ (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) (db : Rookery.RookeryDb) (r : x)
          (db' : Rookery.RookeryDb) (i' : Nat),
          Lanes.Db.DbM.run t m ids i db = Except.ok (r, db', i') →
            ∀ (k : Rookery.RookeryDb.membersCodec.KeyType)
              (row : Rookery.RookeryDb.membersCodec.RowType),
              db'.members.get k = some row →
                db.members.get k = some row ∨
                  ∃ password phc,
                    ctx.request.field? "password" = some password ∧
                      ctx.env.settings.password.hash salt.val ⋯ password = some phc ∧
                        row.hash = phc.encode)
      ((Rookery.routes config draws).task observe
        (Lanes.Http.HandlerM.answer formatError ctx.request (Rookery.Web.signUp ctx csrf)))
  ```
- `Rookery.check_stored`: What the check says of a password is about the hash it was given, and a hash it says to store is the password's Argon2id encoding.
  ```lean
  ∀ (s : Rookery.Web.Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option String),
    (Rookery.Web.check s salt h password stored).stored = stored ∧
      ∀ (hash again : String),
        Rookery.Web.check s salt h password stored = Rookery.Checked.right hash (some again) →
          ∃ phc, s.password.hash salt h password = some phc ∧ again = phc.encode
  ```
- `Rookery.api_again`: Idempotent API replay: replaying a committed `apiChangeTxn` for `(n, seq, op)` on the database that commit left (`db'`) returns the recorded answer without modifying it. Only that immediate replay is covered: a replay after other commits, even with the key's row unchanged, is not.
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : String) (mem mem' : Rookery.Member)
    (seq : Int64) (op : Rookery.Action) (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : Rookery.RookeryDb} {rem : Rookery.ActReply},
    Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db =
        Except.ok (rem, db', i') →
      Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op) m' ids' i₂ db' =
        Except.ok (rem, db', i₂)
  ```
- `Rookery.api_reused`: Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an action `op'` with `op'.text ≠ op.text` aborts with `.reusedSeq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : String) (mem mem' : Rookery.Member)
    (seq : Int64) (op op' : Rookery.Action),
    op'.text ≠ op.text →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Rookery.RookeryDb}
        {rem : Rookery.ActReply},
        Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db =
            Except.ok (rem, db', i') →
          Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op') m' ids' i₂ db' =
            Except.error Rookery.RookeryError.reusedSeq
  ```
- `Rookery.router_requires_auth`: Unauthenticated requests to any protected browser or API route (any route with `auth = .required`) return `.done` (zero DB/crypto/ext effects).
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (∀ (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
        ep ∈ Lanes.Http.Router.endpoints (Rookery.Web.router config s) →
          ∀ (r : Lanes.Http.Request),
            (r = Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req ∨
                req.method = Lanes.Http.Method.head ∧
                  r =
                    have __src := Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req;
                    { method := Lanes.Http.Method.get, path := __src.path, query := __src.query,
                      headers := __src.headers, body := __src.body, arrived_ms := __src.arrived_ms,
                      peerAddr := __src.peerAddr, parsedMultipart := __src.parsedMultipart }) →
              ep.matchesReq Empty Empty r = true →
                ep.auth Empty Empty = Lanes.Http.AuthMode.required) →
      (Rookery.Web.browserAuth config s).verify (req.arrived_ms / 1000) req = none →
        (Rookery.Web.apiAuthScheme s).verify Rookery.Web.BotUser (req.arrived_ms / 1000) req = none →
          Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req) =
            true
  ```
- `Rookery.router_protected`: Rookery's router requires a logged-in user on exactly the endpoints `protectedRoutes` names: a check computed from the router (`Router.auth_required_iff`), so adding or reordering a route changes no proof.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
    ep ∈ Lanes.Http.Router.endpoints (Rookery.Web.router config s) →
      (ep.auth Empty Empty = Lanes.Http.AuthMode.required ↔
        ep.name Empty Empty ∈ Rookery.protectedRoutes)
  ```
- `Rookery.router_protected_requires_auth`: **A request not logged in, matched only by Rookery's protected endpoints, is answered before the database or the password work**: `router_requires_auth` with its premise discharged by `router_protected`.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (∀ (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
        ep ∈ Lanes.Http.Router.endpoints (Rookery.Web.router config s) →
          ∀ (r : Lanes.Http.Request),
            (r = Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req ∨
                req.method = Lanes.Http.Method.head ∧
                  r =
                    have __src := Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req;
                    { method := Lanes.Http.Method.get, path := __src.path, query := __src.query,
                      headers := __src.headers, body := __src.body, arrived_ms := __src.arrived_ms,
                      peerAddr := __src.peerAddr, parsedMultipart := __src.parsedMultipart }) →
              ep.matchesReq Empty Empty r = true → ep.name Empty Empty ∈ Rookery.protectedRoutes) →
      (Rookery.Web.browserAuth config s).verify (req.arrived_ms / 1000) req = none →
        (Rookery.Web.apiAuthScheme s).verify Rookery.Web.BotUser (req.arrived_ms / 1000) req = none →
          Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req) =
            true
  ```
- `Rookery.router_enforces_csrf`: Every mutating browser request (any non-`/api` route) failing `(Web.browserAuth config s).checkCsrf` on the credential its cookie carries (`AuthScheme.extract`), before the session's row is read — `Request.sameOrigin` on anonymous `/signup` and `/login` (`anonCsrf = none`), and both `Request.sameOrigin` and per-session `Auth.checkForm` when authenticated — returns `.done` (zero DB/crypto/ext effects).
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      Lanes.Http.Endpoint.stripPrefix ["api"] req.path = none →
        (Rookery.Web.browserAuth config s).checkCsrf req
              ((Rookery.Web.browserAuth config s).extract req) =
            false →
          Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req) =
            true
  ```
- `Rookery.valid_ofApp`: **`Valid` holds across `Service.ofApp` (`Rookery.valid_ofApp`).**
  ```lean
  ∀ {R D OE : Type} (config : Rookery.Config) (settings : Rookery.Web.Settings)
    (initDb : Rookery.RookeryDb) (requests : List Lanes.Http.Request)
    (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Rookery.RookeryDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Rookery.writes config) Empty)
          (Lanes.Check.Service.AppReply (Rookery.writes config) Empty) OE)
        Rookery.valid_ofApp._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Rookery.writes config) Empty))
        fun x x_1 ↦ []),
    Rookery.Valid config initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Rookery.writes config) (Rookery.Web.router config settings)
                initDb requests observe scenario outside answers)).toSpec.Invariant
        fun s ↦ Rookery.Valid config s.db
  ```
- `Rookery.api_commands_as_caller`: **Principal → command write authorization on `/api` (`Rookery.api_commands_as_caller`).** For any `/api` request `req` authenticated as `a` under `Web.apiAuthScheme s`, every database write command `.txn c` reachable in `((Web.router config s).decide req)`, past every answer a store may give a read (`RouteM.Answers`), acts strictly as `a.user.name`.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (Lanes.Http.Endpoint.stripPrefix ["api"] req.path).isSome = true →
      ∀ {a : Lanes.Http.AuthenticatedAs Rookery.Web.BotUser},
        (Rookery.Web.apiAuthScheme s).authenticate req = some a →
          Lanes.Http.RouteM.CommandsHold (fun {β} c ↦ c.name = a.user.name)
            (Lanes.Http.Router.decide (Rookery.Web.router config s) req)
  ```
- `Rookery.profile_confidential`: **Per-route read confidentiality on `GET /u/<slug>` (`Rookery.profile_confidential`).** Across any two `Loopback` states serving `Web.router config s` at the same `now_ms`, `rngCounter`, `nextCall`, `runCall`, and `mint`, whose stores may fail or not answer a read by one rule (`Loopback.FaultsBy`) — even when `commits`, `nextId`, every account's `members` row but whether it is there (its hash, token and API counter included), `failures`, `apiKeys`, `windows`, every other account's posts, every other session, and every follow row but the viewer's of `slug` differ arbitrarily — if `lb₁.db` and `lb₂.db` agree on whether `slug` has an account (`members.contains`, the one thing of its row a profile reads), on `slug`'s posts and, for the member and session the request's cookie names (`AuthScheme.extract`), on that session's row and whether the member follows `slug`, `Loopback.send` produces the exact same `Http.Response`.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.profile.method) Rookery.profile_confidential._auto_1 →
      autoParam (req.path = Rookery.Web.Routes.profile.path.print slug)
          Rookery.profile_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router config s) lb₁ lb₂)
            Rookery.profile_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.profile_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.profile_confidential._auto_9 →
                (∀ (name : Rookery.Name),
                    Rookery.Name.ofString? slug.text = some name →
                      (lb₁.db Empty Empty).members.contains name.val =
                        (lb₂.db Empty Empty).members.contains name.val) →
                  (∀ (name : Rookery.Name),
                      Rookery.Name.ofString? slug.text = some name →
                        ((lb₁.db Empty Empty).posts.filter fun x ↦ x.author == name.val) =
                          (lb₂.db Empty Empty).posts.filter fun x ↦ x.author == name.val) →
                    (∀ (raw : Lanes.Http.AuthenticatedAs Rookery.Web.SessionCred),
                        (Rookery.Web.browserAuth config s).extract
                              (Lanes.Http.Loopback.arriving (lb₁.now_ms Empty Empty) req) =
                            some raw →
                          (lb₁.db Empty Empty).sessions.get raw.user.user.session =
                              (lb₂.db Empty Empty).sessions.get raw.user.user.session ∧
                            ∀ (name : Rookery.Name),
                              Rookery.Name.ofString? slug.text = some name →
                                (lb₁.db Empty Empty).follows.get (raw.user.user.name.val, name.val) =
                                  (lb₂.db Empty Empty).follows.get
                                    (raw.user.user.name.val, name.val)) →
                      (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.router_routesDisjoint`: **No route shadowing in Rookery (`Rookery.router_routesDisjoint`)**: no two endpoints across Rookery's browser and `/api` sub-routers share a name or match the same HTTP method and URL path.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings),
    Lanes.Http.Router.routesDisjoint (Rookery.Web.router config s) = true
  ```
- `Rookery.signUp_commits`: **A sign-up for a free name commits.** With the name unused and room for another account, it stores the member row it was given, with no token and no API change yet, and nothing else.
  ```lean
  ∀ (config : Rookery.Config) (n hash : String) (bot : Bool) (m : Lanes.Moment)
    {db : Rookery.RookeryDb},
    db.members.get n = none →
      db.members.size < config.maxAccounts →
        Lanes.Db.DbM.wpTotal (Rookery.signUpTxn config n hash bot)
          (fun x db' ↦
            db'.members.get n =
                some { name := n, hash := hash, bot := bot, token := 0, lastSeq := 0 } ∧
              (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                { members := db.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db'.sessions } =
                  db)
          m db
  ```
- `Rookery.logIn_commits`: **A right password at an unlocked account logs in.** On any database whose sessions are stored under their own ids (`SessionsKeyed`, part of `Valid`), for a member whose stored hash is the one checked and who is not locked out at `at_s`, the log-in commits `.loggedIn sid at_s` for every drawn id no stored session holds (`DbM.wpTotalFresh`), with the member's hash replaced by `rehash` if there is one and only `n`'s member and failure rows and the sessions written. Of the sessions: none appears but the new one, and no other account's is closed. While `n` holds fewer than `maxSessions`, the new session is stored and every other is as it was. At the limit the log-in also closes sessions of `n`'s, oldest by start and then id, and which is **not pinned down**: nothing here says the new session is not among them, as it is when `maxSessions = 0` or when `n`'s other sessions all began later (a clock set back) or in the same second under greater ids.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (rehash : Option String) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        (∀ (r : Rookery.RookeryDb.failuresCodec.RowType),
            db.failures.get n = some r →
              Lanes.Auth.Rows.Failures.isLocked config.failures r at_s = false) →
          Rookery.SessionsKeyed db →
            Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.sessions.get id = none)
              (Rookery.logInTxn config at_s n (Rookery.Checked.right mem.hash rehash))
              (fun res db' ↦
                ∃ sid,
                  res = Rookery.LogInResult.loggedIn sid at_s ∧
                    db.sessions.get sid = none ∧
                      (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                          (r : Rookery.RookeryDb.sessionsCodec.RowType),
                          db'.sessions.get k = some r →
                            db.sessions.get k = some r ∨
                              k = sid ∧
                                r = { id := sid, user := n, started_s := at_s, used_s := at_s }) ∧
                        (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                            (r : Rookery.RookeryDb.sessionsCodec.RowType),
                            db.sessions.get k = some r → r.user ≠ n → db'.sessions.get k = some r) ∧
                          ((db.sessions.countWhere fun s ↦ s.user == n) < config.maxSessions →
                              db'.sessions.get sid =
                                  some { id := sid, user := n, started_s := at_s, used_s := at_s } ∧
                                ∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                            db'.members.get n =
                                some
                                  { name := mem.name, hash := rehash.getD mem.hash, bot := mem.bot,
                                    token := mem.token, lastSeq := mem.lastSeq } ∧
                              (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                                (∀ (k : String), k ≠ n → db'.failures.get k = db.failures.get k) ∧
                                  { members := db.members, posts := db'.posts, follows := db'.follows,
                                      windows := db'.windows, apiKeys := db'.apiKeys,
                                      failures := db.failures, sessions := db.sessions } =
                                    db)
              m db
  ```
- `Rookery.logOut_commits`: **Logging out of an open session commits and closes it:** its row is gone, and every other session and table is as it was.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.logOutTxn config at_s n sid)
        (fun ok db' ↦
          ok = true ∧
            db'.sessions.get sid = none ∧
              (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                { members := db'.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db.sessions } =
                  db)
        m db
  ```
- `Rookery.newToken_commits`: **A new API token for a member with an open session commits:** the token returned is the stored one plus one, the member's row holds it, and only that row and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Rookery.SessionOpen config at_s n sid db →
      db.members.get n = some mem →
        mem.name = n →
          Lanes.Db.DbM.wpTotal (Rookery.newTokenTxn config at_s n sid)
            (fun token db' ↦
              token = some (mem.token + 1) ∧
                db'.members.get n =
                    some
                      { name := mem.name, hash := mem.hash, bot := mem.bot, token := mem.token + 1,
                        lastSeq := mem.lastSeq } ∧
                  (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                    (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                      { members := db.members, posts := db'.posts, follows := db'.follows,
                          windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                          sessions := db.sessions } =
                        db)
            m db
  ```
- `Rookery.webAct_post_commits`: **A signed-in member's post under the rate limit is stored under their account.** On any database where `n` has an open session and fewer than `maxPerWindow` posts counted in the window `windowAt` reads, the action commits `.posted id` for every drawn id none of `n`'s posts holds (`DbM.wpTotalFresh`), with the post under `(n, id)` and the window counting it (`windowAfter`); only those two rows and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      (db.members.get n).isSome = true →
        (Rookery.windowAt config at_s n db).snd < config.maxPerWindow.toInt.toNat →
          Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.posts.get (n, id) = none)
            (Rookery.webActTxn config at_s n sid (Rookery.Action.post body))
            (fun reply db' ↦
              ∃ id,
                reply = some (Rookery.ActReply.posted id) ∧
                  db.posts.get (n, id) = none ∧
                    db'.posts.get (n, id) =
                        some { author := n, id := id, body := body.val, posted_s := at_s } ∧
                      (∀ (k : String × Int64), k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
                        db'.windows.get n = some (Rookery.windowAfter config at_s n db) ∧
                          (∀ (k : String), k ≠ n → db'.windows.get k = db.windows.get k) ∧
                            (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                              { members := db'.members, posts := db.posts, follows := db'.follows,
                                  windows := db.windows, apiKeys := db'.apiKeys,
                                  failures := db'.failures, sessions := db.sessions } =
                                db)
            m db
  ```
- `Rookery.webAct_follow_commits`: **A signed-in member's follow is stored:** following another member, not yet followed and under the follow limit, commits `.followed` with the edge `(n, whom)`; only it and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      whom.val ≠ n →
        (db.members.get n).isSome = true →
          (db.members.get whom.val).isSome = true →
            db.follows.get (n, whom.val) = none →
              db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval < Rookery.maxFollowed →
                Lanes.Db.DbM.wpTotal
                  (Rookery.webActTxn config at_s n sid (Rookery.Action.follow whom))
                  (fun reply db' ↦
                    reply = some Rookery.ActReply.followed ∧
                      db'.follows.get (n, whom.val) = some { follower := n, followee := whom.val } ∧
                        (∀ (k : String × String),
                            k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
                          (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                            { members := db'.members, posts := db'.posts, follows := db.follows,
                                windows := db'.windows, apiKeys := db'.apiKeys,
                                failures := db'.failures, sessions := db.sessions } =
                              db)
                  m db
  ```
- `Rookery.webAct_delete_commits`: **A signed-in member's delete removes their post:** it commits `.deleted`, and only that post and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid postId : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {p : Rookery.Post},
    Rookery.SessionOpen config at_s n sid db →
      db.posts.get (n, postId) = some p →
        Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.delete postId))
          (fun reply db' ↦
            reply = some Rookery.ActReply.deleted ∧
              db'.posts.get (n, postId) = none ∧
                (∀ (k : String × Int64), k ≠ (n, postId) → db'.posts.get k = db.posts.get k) ∧
                  (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                    { members := db'.members, posts := db.posts, follows := db'.follows,
                        windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                        sessions := db.sessions } =
                      db)
          m db
  ```
- `Rookery.webAct_unfollow_commits`: **A signed-in member's unfollow removes the edge:** it commits `.unfollowed`, and only the edge `(n, whom)` and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.unfollow whom))
        (fun reply db' ↦
          reply = some Rookery.ActReply.unfollowed ∧
            db'.follows.get (n, whom.val) = none ∧
              (∀ (k : String × String), k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
                (∀ (k : Int64), k ≠ sid → db'.sessions.get k = db.sessions.get k) ∧
                  { members := db'.members, posts := db'.posts, follows := db.follows,
                      windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                      sessions := db.sessions } =
                    db)
        m db
  ```
- `Rookery.api_post_commits`: **A bot's post under the rate limit is stored and recorded.** On any database where `n` holds the token, `seq` is new and fewer than `maxPerWindow` posts are counted in the window `windowAt` reads, the call commits `.posted id` for every drawn id none of `n`'s posts holds (`DbM.wpTotalFresh`), with the post under `(n, id)`, the window counting it (`windowAfter`), `lastSeq` at `seq` and the reply recorded under `keyOf n seq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        mem.token ≠ 0 →
          mem.lastSeq < seq →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              (Rookery.windowAt config at_s n db).snd < config.maxPerWindow.toInt.toNat →
                Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.posts.get (n, id) = none)
                  (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.post body))
                  (fun reply db' ↦
                    ∃ id,
                      reply = Rookery.ActReply.posted id ∧
                        db.posts.get (n, id) = none ∧
                          db'.posts.get (n, id) =
                              some { author := n, id := id, body := body.val, posted_s := at_s } ∧
                            (∀ (k : String × Int64), k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
                              db'.windows.get n = some (Rookery.windowAfter config at_s n db) ∧
                                (∀ (k : String), k ≠ n → db'.windows.get k = db.windows.get k) ∧
                                  db'.members.get n =
                                      some
                                        { name := mem.name, hash := mem.hash, bot := mem.bot,
                                          token := mem.token, lastSeq := seq } ∧
                                    (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                                      db'.apiKeys.get (Rookery.keyOf n seq) =
                                          some
                                            { key := Rookery.keyOf n seq,
                                              requestHash := (Rookery.Action.post body).text,
                                              answer :=
                                                Rookery.apiKeysCodec.payload.encode
                                                  (Rookery.ActReply.posted id),
                                              created_at_ms := Int64.ofNat m.now_ms } ∧
                                        (∀ (k : String),
                                            k ≠ Rookery.keyOf n seq →
                                              k ≠ Rookery.keyOf n mem.lastSeq →
                                                db'.apiKeys.get k = db.apiKeys.get k) ∧
                                          { members := db.members, posts := db.posts,
                                              follows := db'.follows, windows := db.windows,
                                              apiKeys := db.apiKeys, failures := db'.failures,
                                              sessions := db'.sessions } =
                                            db)
                  m db
  ```
- `Rookery.api_follow_commits`: **A bot's follow is stored and recorded:** with its token and a new `seq`, following another member, not yet followed and under the follow limit, commits `.followed` with the edge `(n, whom)`, `lastSeq` at `seq`, and the reply recorded under `keyOf n seq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        mem.token ≠ 0 →
          mem.lastSeq < seq →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              whom.val ≠ n →
                (db.members.get whom.val).isSome = true →
                  db.follows.get (n, whom.val) = none →
                    db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval <
                        Rookery.maxFollowed →
                      Lanes.Db.DbM.wpTotal
                        (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.follow whom))
                        (fun reply db' ↦
                          reply = Rookery.ActReply.followed ∧
                            db'.follows.get (n, whom.val) =
                                some { follower := n, followee := whom.val } ∧
                              (∀ (k : String × String),
                                  k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
                                db'.members.get n =
                                    some
                                      { name := mem.name, hash := mem.hash, bot := mem.bot,
                                        token := mem.token, lastSeq := seq } ∧
                                  (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                                    db'.apiKeys.get (Rookery.keyOf n seq) =
                                        some
                                          { key := Rookery.keyOf n seq,
                                            requestHash := (Rookery.Action.follow whom).text,
                                            answer :=
                                              Rookery.apiKeysCodec.payload.encode
                                                Rookery.ActReply.followed,
                                            created_at_ms := Int64.ofNat m.now_ms } ∧
                                      (∀ (k : String),
                                          k ≠ Rookery.keyOf n seq →
                                            k ≠ Rookery.keyOf n mem.lastSeq →
                                              db'.apiKeys.get k = db.apiKeys.get k) ∧
                                        { members := db.members, posts := db'.posts,
                                            follows := db.follows, windows := db'.windows,
                                            apiKeys := db.apiKeys, failures := db'.failures,
                                            sessions := db'.sessions } =
                                          db)
                        m db
  ```
- `Rookery.api_delete_commits`: **A bot's delete removes its post and is recorded:** with its token and a new `seq` it commits `.deleted`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq postId : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member} {p : Rookery.Post},
    db.members.get n = some mem →
      mem.name = n →
        mem.token ≠ 0 →
          mem.lastSeq < seq →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              db.posts.get (n, postId) = some p →
                Lanes.Db.DbM.wpTotal
                  (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.delete postId))
                  (fun reply db' ↦
                    reply = Rookery.ActReply.deleted ∧
                      db'.posts.get (n, postId) = none ∧
                        (∀ (k : String × Int64), k ≠ (n, postId) → db'.posts.get k = db.posts.get k) ∧
                          db'.members.get n =
                              some
                                { name := mem.name, hash := mem.hash, bot := mem.bot,
                                  token := mem.token, lastSeq := seq } ∧
                            (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                              db'.apiKeys.get (Rookery.keyOf n seq) =
                                  some
                                    { key := Rookery.keyOf n seq,
                                      requestHash := (Rookery.Action.delete postId).text,
                                      answer :=
                                        Rookery.apiKeysCodec.payload.encode Rookery.ActReply.deleted,
                                      created_at_ms := Int64.ofNat m.now_ms } ∧
                                (∀ (k : String),
                                    k ≠ Rookery.keyOf n seq →
                                      k ≠ Rookery.keyOf n mem.lastSeq →
                                        db'.apiKeys.get k = db.apiKeys.get k) ∧
                                  { members := db.members, posts := db.posts, follows := db'.follows,
                                      windows := db'.windows, apiKeys := db.apiKeys,
                                      failures := db'.failures, sessions := db'.sessions } =
                                    db)
                  m db
  ```
- `Rookery.api_unfollow_commits`: **A bot's unfollow removes the edge and is recorded:** with its token and a new `seq` it commits `.unfollowed`, with `lastSeq` at `seq` and the reply recorded under `keyOf n seq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        mem.token ≠ 0 →
          mem.lastSeq < seq →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              Lanes.Db.DbM.wpTotal
                (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.unfollow whom))
                (fun reply db' ↦
                  reply = Rookery.ActReply.unfollowed ∧
                    db'.follows.get (n, whom.val) = none ∧
                      (∀ (k : String × String),
                          k ≠ (n, whom.val) → db'.follows.get k = db.follows.get k) ∧
                        db'.members.get n =
                            some
                              { name := mem.name, hash := mem.hash, bot := mem.bot,
                                token := mem.token, lastSeq := seq } ∧
                          (∀ (k : String), k ≠ n → db'.members.get k = db.members.get k) ∧
                            db'.apiKeys.get (Rookery.keyOf n seq) =
                                some
                                  { key := Rookery.keyOf n seq,
                                    requestHash := (Rookery.Action.unfollow whom).text,
                                    answer :=
                                      Rookery.apiKeysCodec.payload.encode Rookery.ActReply.unfollowed,
                                    created_at_ms := Int64.ofNat m.now_ms } ∧
                              (∀ (k : String),
                                  k ≠ Rookery.keyOf n seq →
                                    k ≠ Rookery.keyOf n mem.lastSeq →
                                      db'.apiKeys.get k = db.apiKeys.get k) ∧
                                { members := db.members, posts := db'.posts, follows := db.follows,
                                    windows := db'.windows, apiKeys := db.apiKeys,
                                    failures := db'.failures, sessions := db'.sessions } =
                                  db)
                m db
  ```
- `Rookery.timeline_confidential`: **Read confidentiality on `GET /timeline` (`Rookery.timeline_confidential`).** Across any two `Loopback` states serving `Web.router config s` at the same `now_ms`, `rngCounter`, `nextCall`, `runCall` and `mint`, whose stores may fail or not answer a read by one rule (`Loopback.FaultsBy`), whatever else differs — `members`, `windows`, `failures`, `apiKeys`, every other session, every other account's follow rows and the posts of accounts the reader does not follow — `Loopback.send` produces the exact same `Http.Response` if, for the member and session the request's cookie names (`AuthScheme.extract`), the databases agree on that session's row and on the reader's timeline (`SameTimeline`). A request whose cookie names no one is answered alike with no hypothesis on the databases.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.timeline.method)
        Rookery.timeline_confidential._auto_1 →
      autoParam (req.path = Rookery.Web.Routes.timeline.path.print ())
          Rookery.timeline_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router config s) lb₁ lb₂)
            Rookery.timeline_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.timeline_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.timeline_confidential._auto_9 →
                (∀ (raw : Lanes.Http.AuthenticatedAs Rookery.Web.SessionCred),
                    (Rookery.Web.browserAuth config s).extract
                          (Lanes.Http.Loopback.arriving (lb₁.now_ms Empty Empty) req) =
                        some raw →
                      (lb₁.db Empty Empty).sessions.get raw.user.user.session =
                          (lb₂.db Empty Empty).sessions.get raw.user.user.session ∧
                        Rookery.SameTimeline raw.user.user.name.val (lb₁.db Empty Empty)
                          (lb₂.db Empty Empty)) →
                  (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.api_timeline_confidential`: **Read confidentiality on `GET /api/timeline` (`Rookery.api_timeline_confidential`).** As `timeline_confidential`, for a bot: the two responses are the same if, for whoever the request's bearer token authenticates as (`Loopback.arriving`), the databases agree on that member's row, which holds the token's generation, and on the bot's timeline (`SameTimeline`).
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.apiTimeline.method)
        Rookery.api_timeline_confidential._auto_1 →
      autoParam
          (req.path =
            ((Rookery.Web.apiSubRouter config s).under Rookery.Web.Routes.apiTimeline).path.print ())
          Rookery.api_timeline_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router config s) lb₁ lb₂)
            Rookery.api_timeline_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.api_timeline_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.api_timeline_confidential._auto_9 →
                (∀ (me : Lanes.Http.AuthenticatedAs Rookery.Web.BotUser),
                    (Rookery.Web.apiAuthScheme s).authenticate
                          (Lanes.Http.Loopback.arriving (lb₁.now_ms Empty Empty) req) =
                        some me →
                      (lb₁.db Empty Empty).members.get me.user.name.val =
                          (lb₂.db Empty Empty).members.get me.user.name.val ∧
                        Rookery.SameTimeline me.user.name.val (lb₁.db Empty Empty)
                          (lb₂.db Empty Empty)) →
                  (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.api_profile_confidential`: **Read confidentiality on `GET /api/u/<slug>` (`Rookery.api_profile_confidential`).** As `profile_confidential`, for the JSON API: if the two databases agree on whether `slug` has an account and on `slug`'s posts, `Loopback.send` produces the exact same `Http.Response`, whatever else differs, every `members` row included.
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.apiProfile.method)
        Rookery.api_profile_confidential._auto_1 →
      autoParam
          (req.path =
            ((Rookery.Web.apiSubRouter config s).under Rookery.Web.Routes.apiProfile).path.print slug)
          Rookery.api_profile_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router config s) lb₁ lb₂)
            Rookery.api_profile_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.api_profile_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.api_profile_confidential._auto_9 →
                (∀ (name : Rookery.Name),
                    Rookery.Name.ofString? slug.text = some name →
                      (lb₁.db Empty Empty).members.contains name.val =
                        (lb₂.db Empty Empty).members.contains name.val) →
                  (∀ (name : Rookery.Name),
                      Rookery.Name.ofString? slug.text = some name →
                        ((lb₁.db Empty Empty).posts.filter fun x ↦ x.author == name.val) =
                          (lb₂.db Empty Empty).posts.filter fun x ↦ x.author == name.val) →
                    (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.profile_posts_confidential`: **Read confidentiality on `GET /u/<slug>/posts` (`Rookery.profile_posts_confidential`).** The fragment of `slug`'s posts depends on those posts alone — the route reads no credential, so the browser's scheme reads no session for it: if the two databases agree on them, `Loopback.send` produces the exact same `Http.Response`, whatever else differs, their stores faulting by one rule (`Loopback.FaultsBy`).
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.profilePosts.method)
        Rookery.profile_posts_confidential._auto_1 →
      autoParam (req.path = Rookery.Web.Routes.profilePosts.path.print slug)
          Rookery.profile_posts_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router config s) lb₁ lb₂)
            Rookery.profile_posts_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.profile_posts_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.profile_posts_confidential._auto_9 →
                (∀ (name : Rookery.Name),
                    Rookery.Name.ofString? slug.text = some name →
                      ((lb₁.db Empty Empty).posts.filter fun x ↦ x.author == name.val) =
                        (lb₂.db Empty Empty).posts.filter fun x ↦ x.author == name.val) →
                  (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.browser_session_open`: **A session logged out lets no one in (`Rookery.browser_session_open`).** Whoever the browser's scheme lets in on any route, by a store that may fail or not answer a read (`Loopback.FaultsBy`), is the member and the session the request's cookie names, read at the time the request arrived, and that session's row is stored, the member's, and live at that time: a session logged out, closed at the limit, or expired lets no cookie in, on the routes that need a log-in and on those that only show more to one (`GET /u/<slug>`, `GET /login`).
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    {lb : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd}
    {rule : Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError},
    Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb →
      ∀ (req : Lanes.Http.Request) {me : Lanes.Http.AuthenticatedAs Rookery.Web.BrowserUser},
        (Rookery.Web.browserAuth config s).admittedBy
              (fun {β} q ↦ lb.runQuery Empty Empty lb.moment (lb.db Empty Empty) q) req =
            some me →
          ∃ raw,
            (Rookery.Web.browserAuth config s).extract req = some raw ∧
              me.user = raw.user.user ∧
                raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
                  ∃ r,
                    (lb.db Empty Empty).sessions.get me.user.session = some r ∧
                      r.user = me.user.name.val ∧
                        Lanes.Auth.Rows.Sessions.SessionRow.live config.sessions r
                            (max raw.user.at_s r.used_s) =
                          true
  ```

## 5. The propositions those statements name
- `Rookery.Valid`: Full domain invariant: bounds, `posts` and `follows` foreign keys, and keyed `members` and `sessions`.
  ```lean
  fun config db ↦
    Rookery.Bounded config db ∧
      Rookery.PostsForeignKey db ∧
        Rookery.FollowsForeignKey db ∧ Rookery.MembersKeyed db ∧ Rookery.SessionsKeyed db
  ```
- `Rookery.Bounded`: Combined rate-limit and failed-login bounds.
  ```lean
  fun config db ↦ Rookery.WindowsWithin config db ∧ Rookery.FailuresBounded config db
  ```
- `Rookery.PostsForeignKey`: Every post's author exists in `members`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.postsCodec.KeyType) (p : Rookery.RookeryDb.postsCodec.RowType),
      db.posts.get k = some p → (db.members.get p.author).isSome = true
  ```
- `Rookery.FollowsForeignKey`: Both follower and followee of every follow edge exist in `members`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.followsCodec.KeyType) (f : Rookery.RookeryDb.followsCodec.RowType),
      db.follows.get k = some f →
        (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Rookery.protectedRoutes`: The routes of `Web.router` that require a logged-in user, by name: logging out, a token, the timeline, posting, deleting, following, unfollowing, and their `/api` calls.
  ```lean
  ["logout", "token", "timeline", "post", "delete", "follow", "unfollow", "api-timeline", "api-post",
    "api-delete", "api-follow", "api-unfollow"]
  ```
- `Rookery.SessionsKeyed`: Every session row is stored under its own `id`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType) (s : Rookery.RookeryDb.sessionsCodec.RowType),
      db.sessions.get k = some s → s.id = k
  ```
- `Rookery.SessionOpen`: Session `sid` is `n`'s and open at `at_s`: stored under its own id, neither idle nor too old.
  ```lean
  fun config at_s n sid db ↦
    ∃ r,
      db.sessions.get sid = some r ∧
        r.id = sid ∧
          r.user = n ∧
            Lanes.Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true
  ```
- `Rookery.windowAt`: The rate-limit window a post by `n` at `at_s` counts in, as `postTxn` reads it: its start and the posts counted so far. A window that has run out, or none stored, starts a new one at `at_s`.
  ```lean
  fun config at_s n db ↦
    have w := (db.windows.get n).getD { name := n, start_s := at_s, count := 0 };
    if w.start_s.toInt + ↑config.window_s ≤ at_s.toInt then (at_s, 0)
    else (w.start_s, w.count.toInt.toNat)
  ```
- `Rookery.windowAfter`: `n`'s rate-limit window once a post at `at_s` is counted in it.
  ```lean
  fun config at_s n db ↦
    { name := n, start_s := (Rookery.windowAt config at_s n db).fst,
      count := Int64.ofNat ((Rookery.windowAt config at_s n db).snd + 1) }
  ```
- `Rookery.MembersKeyed`: Every member row is stored under its own `name`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.membersCodec.KeyType) (m : Rookery.RookeryDb.membersCodec.RowType),
      db.members.get k = some m → m.name = k
  ```
- `Rookery.WindowsWithin`: No rate-limit window holds more than `maxPerWindow` posts.
  ```lean
  fun config db ↦
    ∀ (k : Rookery.RookeryDb.windowsCodec.KeyType) (w : Rookery.RookeryDb.windowsCodec.RowType),
      db.windows.get k = some w → Rookery.Window.Within config w
  ```
- `Rookery.FailuresBounded`: No account holds more than `maxFailures` failed log-ins, and reaching the limit sets `locked`.
  ```lean
  fun config db ↦
    ∀ (u : Rookery.RookeryDb.failuresCodec.KeyType) (r : Rookery.RookeryDb.failuresCodec.RowType),
      db.failures.get u = some r →
        Lanes.Auth.Attempts.Bounded config.maxFailures.toInt.toNat
          (Lanes.Auth.Rows.AttemptsRow.attempts r)
  ```
- `Rookery.Window.Within`: A rate-limit window holds at most `maxPerWindow` posts.
  ```lean
  fun config w ↦ w.count.toInt ≤ config.maxPerWindow.toInt
  ```

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- SQLite's binding
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- The PostgreSQL client's IO
- The typed store's driver
- SQLite as a store
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
