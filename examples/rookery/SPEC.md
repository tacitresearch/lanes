# What is proved of `rookery`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- `Rookery.spec` (`Rookery/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- `Rookery.apiTxn`: commits by `Rookery.api_post_commits`, `Rookery.api_follow_commits`, `Rookery.api_delete_commits`, `Rookery.api_unfollow_commits`
- `Rookery.logInTxn`: commits by `Rookery.logIn_commits`
- `Rookery.logOutTxn`: commits by `Rookery.logOut_commits`
- `Rookery.newTokenTxn`: commits by `Rookery.newToken_commits`
- `Rookery.signUpTxn`: commits by `Rookery.signUp_commits`
- `Rookery.webActTxn`: commits by `Rookery.webAct_post_commits`, `Rookery.webAct_follow_commits`, `Rookery.webAct_delete_commits`, `Rookery.webAct_unfollow_commits`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Rookery.Web.router` (`Rookery/Web/Router.lean`)
  - GET `/style.css` (`assets`): no login required
  - GET `/` (`home`): no login required
  - GET `/login` (`login-page`): no login required
  - POST `/signup` (`signup`): no login required
  - POST `/login` (`login`): no login required
  - POST `/logout` (`logout`): login required
  - POST `/token` (`token`): login required
  - GET `/timeline` (`timeline`): login required
  - GET `/timeline/live` (`timeline-live`): login required
  - POST `/post` (`post`): login required
  - POST `/delete` (`delete`): login required
  - POST `/follow` (`follow`): login required
  - POST `/unfollow` (`unfollow`): login required
  - GET `/u/:any` (`profile`): no login required
  - GET `/u/:any/posts` (`profile-posts`): no login required
  - GET `/api/timeline` (`api-timeline`): login required
  - POST `/api/post` (`api-post`): login required, CSRF check off
  - POST `/api/delete` (`api-delete`): login required, CSRF check off
  - POST `/api/follow` (`api-follow`): login required, CSRF check off
  - POST `/api/unfollow` (`api-unfollow`): login required, CSRF check off
  - GET `/api/u/:any` (`api-profile`): no login required
  - Auth scheme in `Rookery.Web.apiSubRouter`: `Rookery.Web.apiAuthScheme`
  - Auth scheme in `Rookery.Web.browserSubRouter`: `Rookery.Web.browserAuth`

## 4. Gated theorems (statements, without proofs)
- `Rookery.others_kept`: A command that commits leaves every other account's rows as they were.
  ```lean
  ∀ (config : Rookery.Config) {β : Type} (c : Rookery.Cmd β) (m : Lanes.Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : Rookery.RookeryDb} {r : β},
    Rookery.Valid config db →
      Eq (Lanes.Db.DbM.run ((Rookery.cmdHandler config).run c) m ids i db)
          (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
        Rookery.SameOthers c.name.val db db'
  ```
- `Rookery.valid_service`: **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that …
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X]
    (app : Lanes.Check.Service.Setup X Rookery.RookeryDb Rookery.RookeryError Unit Unit R D OE)
    (config : Rookery.Config) (settings : Rookery.Web.Settings),
    Rookery.Valid config app.db →
      (∀ (x : X),
          Exists fun observe ↦
            Exists fun request ↦
              Exists fun draws ↦
                Eq (app.task x) (Rookery.route config settings observe request draws)) →
        autoParam (Eq app.taskAt Option.none) Rookery.valid_service._auto_1 →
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
- `Rookery.social_invariant_sql`: Every raw database the store reaches, running as SQL every transaction rookery writes with …
  ```lean
  ∀ (config : Rookery.Config),
    (Lanes.Db.DbM.Semantics.sqlSpec (Rookery.spec config).alphabet
          (Lanes.Db.Sql.State.empty Rookery.RookeryDb.schema)).Invariant
      fun w ↦ Exists fun s ↦ And (Rookery.instDbStateRookeryDb.Stores w.db s) (Rookery.Valid config s)
  ```
- `Rookery.logIn_against`: Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (checked : Rookery.Checked)
    (m : Lanes.Moment) (ids : Nat → Int64) (i i' : Nat) {db db' : Rookery.RookeryDb}
    {r : Rookery.LogInResult},
    Eq (Lanes.Db.DbM.run (Rookery.logInTxn config at_s n checked) m ids i db)
        (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
      Eq (Option.map (fun x ↦ x.hash) (db.members.get n)) checked.stored
  ```
- `Rookery.logInAgainst_current`: **A stale check opens no session.** Whatever the log-in route commits once it has read the …
  ```lean
  ∀ {R : Type} (config : Rookery.Config) (draws : List ByteArray)
    (ctx : Lanes.Http.Ctx Rookery.Web.AppEnv) (csrf : Option String) (name : Rookery.Name)
    (password : String) (stored : Option String) (observe : Lanes.Http.Response → R),
    Lanes.Check.Service.NoCalls
      (fun {x} t ↦
        ∀ (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) (db : Rookery.RookeryDb) (r : x)
          (db' : Rookery.RookeryDb) (i' : Nat),
          Eq (Lanes.Db.DbM.run t m ids i db)
              (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
            Eq (Option.map (fun x ↦ x.hash) (db.members.get name.val)) stored)
      ((Rookery.routes config draws).task observe
        (Lanes.Db.Workflow.Of.map Lanes.Http.RouteResult.response
          (Rookery.Web.logInAgainst ctx csrf name password stored)))
  ```
- `Rookery.signUp_stores_hash`: **A password is hashed before it is stored.** Whatever the sign-up handler commits, each member …
  ```lean
  ∀ {R : Type} (config : Rookery.Config) (draws : List ByteArray)
    (ctx : Lanes.Http.Ctx Rookery.Web.AppEnv) (csrf : Option String)
    (observe : Lanes.Http.Response → R),
    have salt := (Lanes.Check.Service.Routes.drawNext 16 draws).fst;
    Lanes.Check.Service.NoCalls
      (fun {x} t ↦
        ∀ (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) (db : Rookery.RookeryDb) (r : x)
          (db' : Rookery.RookeryDb) (i' : Nat),
          Eq (Lanes.Db.DbM.run t m ids i db)
              (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
            ∀ (k : Rookery.RookeryDb.membersCodec.KeyType)
              (row : Rookery.RookeryDb.membersCodec.RowType),
              Eq (db'.members.get k) (Option.some row) →
                Or (Eq (db.members.get k) (Option.some row))
                  (Exists fun password ↦
                    Exists fun phc ↦
                      And (Eq (ctx.request.field? "password") (Option.some password))
                        (And
                          (Eq (ctx.env.settings.password.hash salt.val ⋯ password) (Option.some phc))
                          (Eq row.hash phc.encode))))
      ((Rookery.routes config draws).task observe
        (Lanes.Db.Workflow.Of.map Lanes.Http.RouteResult.response (Rookery.Web.signUp ctx csrf)))
  ```
- `Rookery.check_stored`: What the check says of a password is about the hash it was given, and a hash it says to store …
  ```lean
  ∀ (s : Rookery.Web.Settings) (salt : ByteArray) (h : Eq salt.size 16) (password : String)
    (stored : Option String),
    And (Eq (Rookery.Web.check s salt h password stored).stored stored)
      (∀ (hash again : String),
        Eq (Rookery.Web.check s salt h password stored)
            (Rookery.Checked.right hash (Option.some again)) →
          Exists fun phc ↦
            And (Eq (s.password.hash salt h password) (Option.some phc)) (Eq again phc.encode))
  ```
- `Rookery.api_again`: Idempotent API replay: replaying a committed `apiChangeTxn` for `(n, seq, op)` returns the …
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : String) (mem mem' : Rookery.Member)
    (seq : Int64) (op : Rookery.Action) (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat)
    {db db' : Rookery.RookeryDb} {rem : Rookery.ActReply},
    Eq (Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db)
        (Except.ok { fst := rem, snd := { fst := db', snd := i' } }) →
      Eq (Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op) m' ids' i₂ db')
        (Except.ok { fst := rem, snd := { fst := db', snd := i₂ } })
  ```
- `Rookery.api_reused`: Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an …
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : String) (mem mem' : Rookery.Member)
    (seq : Int64) (op op' : Rookery.Action),
    Ne op'.text op.text →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Rookery.RookeryDb}
        {rem : Rookery.ActReply},
        Eq (Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db)
            (Except.ok { fst := rem, snd := { fst := db', snd := i' } }) →
          Eq (Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op') m' ids' i₂ db')
            (Except.error Rookery.RookeryError.reusedSeq)
  ```
- `Rookery.router_requires_auth`: Unauthenticated requests to any protected browser or API route (any route with …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (∀ (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
        List.instMembership.mem ((Rookery.Web.router config s).endpoints Empty Empty) ep →
          ∀ (r : Lanes.Http.Request),
            Or (Eq r (Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req))
                (And (Eq req.method Lanes.Http.Method.head)
                  (Eq r
                    (have __src := Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req;
                    { method := Lanes.Http.Method.get, path := __src.path, query := __src.query,
                      headers := __src.headers, body := __src.body, arrived_ms := __src.arrived_ms,
                      peerAddr := __src.peerAddr, parsedMultipart := __src.parsedMultipart }))) →
              Eq (ep.matchesReq Empty Empty r) Bool.true →
                Eq (ep.auth Empty Empty) Lanes.Http.AuthMode.required) →
      Eq
          ((Rookery.Web.browserAuth s).verify Rookery.Web.BrowserUser
            (instHDiv.hDiv req.arrived_ms 1000) req)
          Option.none →
        Eq
            ((Rookery.Web.apiAuthScheme s).verify Rookery.Web.BotUser
              (instHDiv.hDiv req.arrived_ms 1000) req)
            Option.none →
          Eq
            (Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req))
            Bool.true
  ```
- `Rookery.router_protected`: Rookery's router requires a logged-in user on exactly the endpoints named here: logging out, …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
    List.instMembership.mem ((Rookery.Web.router config s).endpoints Empty Empty) ep →
      Iff (Eq (ep.auth Empty Empty) Lanes.Http.AuthMode.required)
        (List.instMembership.mem
          (List.cons "logout"
            (List.cons "token"
              (List.cons "timeline"
                (List.cons "timeline-live"
                  (List.cons "post"
                    (List.cons "delete"
                      (List.cons "follow"
                        (List.cons "unfollow"
                          (List.cons "api-timeline"
                            (List.cons "api-post"
                              (List.cons "api-delete"
                                (List.cons "api-follow"
                                  (List.cons "api-unfollow" List.nil)))))))))))))
          (ep.name Empty Empty))
  ```
- `Rookery.router_protected_requires_auth`: **A request not logged in, matched only by Rookery's protected endpoints, is answered before …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (∀ (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
        List.instMembership.mem ((Rookery.Web.router config s).endpoints Empty Empty) ep →
          ∀ (r : Lanes.Http.Request),
            Or (Eq r (Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req))
                (And (Eq req.method Lanes.Http.Method.head)
                  (Eq r
                    (have __src := Lanes.Http.Router.normalizeReq (Rookery.Web.router config s) req;
                    { method := Lanes.Http.Method.get, path := __src.path, query := __src.query,
                      headers := __src.headers, body := __src.body, arrived_ms := __src.arrived_ms,
                      peerAddr := __src.peerAddr, parsedMultipart := __src.parsedMultipart }))) →
              Eq (ep.matchesReq Empty Empty r) Bool.true →
                List.instMembership.mem
                  (List.cons "logout"
                    (List.cons "token"
                      (List.cons "timeline"
                        (List.cons "timeline-live"
                          (List.cons "post"
                            (List.cons "delete"
                              (List.cons "follow"
                                (List.cons "unfollow"
                                  (List.cons "api-timeline"
                                    (List.cons "api-post"
                                      (List.cons "api-delete"
                                        (List.cons "api-follow"
                                          (List.cons "api-unfollow" List.nil)))))))))))))
                  (ep.name Empty Empty)) →
      Eq
          ((Rookery.Web.browserAuth s).verify Rookery.Web.BrowserUser
            (instHDiv.hDiv req.arrived_ms 1000) req)
          Option.none →
        Eq
            ((Rookery.Web.apiAuthScheme s).verify Rookery.Web.BotUser
              (instHDiv.hDiv req.arrived_ms 1000) req)
            Option.none →
          Eq
            (Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req))
            Bool.true
  ```
- `Rookery.router_enforces_csrf`: Every mutating browser request (any non-`/api` route) failing `(Web.browserAuth s).checkCsrf` — …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    Eq req.method.isMutating Bool.true →
      Eq (Lanes.Http.Endpoint.stripPrefix (List.cons "api" List.nil) req.path) Option.none →
        Eq ((Rookery.Web.browserAuth s).checkCsrf req ((Rookery.Web.browserAuth s).authenticate req))
            Bool.false →
          Eq
            (Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router config s) req))
            Bool.true
  ```
- `Rookery.valid_ofApp`: **`Valid` holds across `Service.ofApp` (`Rookery.valid_ofApp`).**
  ```lean
  ∀ {R D OE : Type} (config : Rookery.Config) (settings : Rookery.Web.Settings)
    (initDb : Rookery.RookeryDb) (requests : List Lanes.Http.Request)
    (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Rookery.RookeryDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Rookery.spec config) Empty)
          (Lanes.Check.Service.AppReply (Rookery.spec config) Empty) OE)
        Rookery.valid_ofApp._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Rookery.spec config) Empty)) fun x x_1 ↦
        List.nil),
    Rookery.Valid config initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Rookery.spec config) (Rookery.Web.router config settings)
                initDb requests observe scenario outside answers)).toSpec.Invariant
        fun s ↦ Rookery.Valid config s.db
  ```
- `Rookery.api_commands_as_caller`: **Principal → command write authorization on `/api` (`Rookery.api_commands_as_caller`).**
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    Eq (Lanes.Http.Endpoint.stripPrefix (List.cons "api" List.nil) req.path).isSome Bool.true →
      ∀ {a : Lanes.Http.AuthenticatedAs Rookery.Web.BotUser},
        Eq ((Rookery.Web.apiAuthScheme s).authenticate req) (Option.some a) →
          Lanes.Http.RouteM.CommandsHold (fun {β} c ↦ Eq c.name a.user.name)
            (Lanes.Http.Router.decide (Rookery.Web.router config s) req)
  ```
- `Rookery.profile_confidential`: **Per-route read confidentiality on `GET /u/<slug>` (`Rookery.profile_confidential`).**
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (Eq req.method Rookery.Web.Routes.profile.method) Rookery.profile_confidential._auto_1 →
      autoParam (Eq req.path (Rookery.Web.Routes.profile.path.print slug))
          Rookery.profile_confidential._auto_3 →
        autoParam (Eq (lb₁.router Empty Empty) (Rookery.Web.router config s))
            Rookery.profile_confidential._auto_5 →
          autoParam (Eq (lb₂.router Empty Empty) (Rookery.Web.router config s))
              Rookery.profile_confidential._auto_7 →
            autoParam (Eq (lb₁.now_ms Empty Empty) (lb₂.now_ms Empty Empty))
                Rookery.profile_confidential._auto_9 →
              autoParam (Eq (lb₁.rngCounter Empty Empty) (lb₂.rngCounter Empty Empty))
                  Rookery.profile_confidential._auto_11 →
                autoParam (Eq (lb₁.nextCall Empty Empty) (lb₂.nextCall Empty Empty))
                    Rookery.profile_confidential._auto_13 →
                  autoParam (Eq (lb₁.runCall Empty Empty) (lb₂.runCall Empty Empty))
                      Rookery.profile_confidential._auto_15 →
                    autoParam (Eq (lb₁.mint Empty Empty) (lb₂.mint Empty Empty))
                        Rookery.profile_confidential._auto_17 →
                      autoParam
                          (∀ {β : Type} (m : Lanes.Moment)
                            (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                            Eq (lb₁.runQuery Empty Empty m (lb₁.db Empty Empty) q)
                              (Rookery.profile_confidential.match_21
                                (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                (Lanes.Db.DbM.runQuery q m (lb₁.db Empty Empty))
                                (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                          Rookery.profile_confidential._auto_19 →
                        autoParam
                            (∀ {β : Type} (m : Lanes.Moment)
                              (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                              Eq (lb₂.runQuery Empty Empty m (lb₂.db Empty Empty) q)
                                (Rookery.profile_confidential.match_21
                                  (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                  (Lanes.Db.DbM.runQuery q m (lb₂.db Empty Empty))
                                  (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                            Rookery.profile_confidential._auto_23 →
                          (∀ (name : Rookery.Name),
                              Eq (Rookery.Name.ofString? slug.text) (Option.some name) →
                                Eq ((lb₁.db Empty Empty).members.get name.val)
                                  ((lb₂.db Empty Empty).members.get name.val)) →
                            (∀ (name : Rookery.Name),
                                Eq (Rookery.Name.ofString? slug.text) (Option.some name) →
                                  Eq
                                    ((lb₁.db Empty Empty).posts.filter fun x ↦
                                      String.instLinearOrderPackage.beq x.author name.val)
                                    ((lb₂.db Empty Empty).posts.filter fun x ↦
                                      String.instLinearOrderPackage.beq x.author name.val)) →
                              Eq (lb₁.send req).snd (lb₂.send req).snd
  ```
- `Rookery.router_routesDisjoint`: **No route shadowing in Rookery (`Rookery.router_routesDisjoint`)**: no two endpoints across …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings),
    Eq (Lanes.Http.Router.routesDisjoint (Rookery.Web.router config s)) Bool.true
  ```
- `Rookery.signUp_commits`: **A sign-up for a free name commits.** With the name unused and room for another account, it …
  ```lean
  ∀ (config : Rookery.Config) (n hash : String) (bot : Bool) (m : Lanes.Moment)
    {db : Rookery.RookeryDb},
    Eq (db.members.get n) Option.none →
      instLTNat.lt db.members.size config.maxAccounts →
        Lanes.Db.DbM.wpTotal (Rookery.signUpTxn config n hash bot)
          (fun x db' ↦
            And
              (Eq (db'.members.get n)
                (Option.some { name := n, hash := hash, bot := bot, token := 0, lastSeq := 0 }))
              (And (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                (Eq
                  { members := db.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db'.sessions }
                  db)))
          m db
  ```
- `Rookery.logIn_commits`: **A right password at an unlocked account logs in.** For a member whose stored hash is the one …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (rehash : Option String) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        (∀ (r : Rookery.RookeryDb.failuresCodec.RowType),
            Eq (db.failures.get n) (Option.some r) →
              Eq (Lanes.Auth.Rows.Failures.isLocked config.failures r at_s) Bool.false) →
          Eq db.sessions.size 0 →
            instLTNat.lt 0 config.maxSessions →
              Lanes.Db.DbM.wpTotal
                (Rookery.logInTxn config at_s n (Rookery.Checked.right mem.hash rehash))
                (fun res db' ↦
                  Exists fun sid ↦
                    And (Eq res (Rookery.LogInResult.loggedIn sid at_s))
                      (And
                        (Eq (db'.sessions.get sid)
                          (Option.some { id := sid, user := n, started_s := at_s, used_s := at_s }))
                        (And
                          (Eq (db'.members.get n)
                            (Option.some
                              { name := mem.name, hash := rehash.getD mem.hash, bot := mem.bot,
                                token := mem.token, lastSeq := mem.lastSeq }))
                          (And (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                            (And
                              (∀ (k : String), Ne k n → Eq (db'.failures.get k) (db.failures.get k))
                              (Eq
                                { members := db.members, posts := db'.posts, follows := db'.follows,
                                  windows := db'.windows, apiKeys := db'.apiKeys,
                                  failures := db.failures, sessions := db.sessions }
                                db))))))
                m db
  ```
- `Rookery.logOut_commits`: **Logging out of an open session commits and closes it:** its row is gone, and every other …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.logOutTxn config at_s n sid)
        (fun ok db' ↦
          And (Eq ok Bool.true)
            (And (Eq (db'.sessions.get sid) Option.none)
              (And (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                (Eq
                  { members := db'.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db.sessions }
                  db))))
        m db
  ```
- `Rookery.newToken_commits`: **A new API token for a member with an open session commits:** the token returned is the …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Rookery.SessionOpen config at_s n sid db →
      Eq (db.members.get n) (Option.some mem) →
        Eq mem.name n →
          Lanes.Db.DbM.wpTotal (Rookery.newTokenTxn config at_s n sid)
            (fun token db' ↦
              And (Eq token (Option.some (instHAdd.hAdd mem.token 1)))
                (And
                  (Eq (db'.members.get n)
                    (Option.some
                      { name := mem.name, hash := mem.hash, bot := mem.bot,
                        token := instHAdd.hAdd mem.token 1, lastSeq := mem.lastSeq }))
                  (And (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                    (And (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                      (Eq
                        { members := db.members, posts := db'.posts, follows := db'.follows,
                          windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                          sessions := db.sessions }
                        db)))))
            m db
  ```
- `Rookery.webAct_post_commits`: **A signed-in member's first post is stored under their account** (`postTxn_first`): the …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Eq (db.members.get n).isSome Bool.true →
        (∀ (id : Int64), Eq (db.posts.get { fst := n, snd := id }) Option.none) →
          Eq (db.windows.get n) Option.none →
            instLTInt64.lt 0 config.maxPerWindow →
              Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.post body))
                (fun reply db' ↦
                  Exists fun id ↦
                    And (Eq reply (Option.some (Rookery.ActReply.posted id)))
                      (And
                        (Eq (db'.posts.get { fst := n, snd := id })
                          (Option.some { author := n, id := id, body := body.val, posted_s := at_s }))
                        (And
                          (∀ (k : Prod String Int64),
                            Ne k { fst := n, snd := id } → Eq (db'.posts.get k) (db.posts.get k))
                          (And
                            (Eq (db'.windows.get n)
                              (Option.some { name := n, start_s := at_s, count := 1 }))
                            (And (∀ (k : String), Ne k n → Eq (db'.windows.get k) (db.windows.get k))
                              (And
                                (∀ (k : Int64),
                                  Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                                (Eq
                                  { members := db'.members, posts := db.posts, follows := db'.follows,
                                    windows := db.windows, apiKeys := db'.apiKeys,
                                    failures := db'.failures, sessions := db.sessions }
                                  db)))))))
                m db
  ```
- `Rookery.webAct_follow_commits`: **A signed-in member's follow is stored:** following another member, not yet followed and …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Ne whom.val n →
        Eq (db.members.get n).isSome Bool.true →
          Eq (db.members.get whom.val).isSome Bool.true →
            Eq (db.follows.get { fst := n, snd := whom.val }) Option.none →
              instLTNat.lt (db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval)
                  Rookery.maxFollowed →
                Lanes.Db.DbM.wpTotal
                  (Rookery.webActTxn config at_s n sid (Rookery.Action.follow whom))
                  (fun reply db' ↦
                    And (Eq reply (Option.some Rookery.ActReply.followed))
                      (And
                        (Eq (db'.follows.get { fst := n, snd := whom.val })
                          (Option.some { follower := n, followee := whom.val }))
                        (And
                          (∀ (k : Prod String String),
                            Ne k { fst := n, snd := whom.val } →
                              Eq (db'.follows.get k) (db.follows.get k))
                          (And (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                            (Eq
                              { members := db'.members, posts := db'.posts, follows := db.follows,
                                windows := db'.windows, apiKeys := db'.apiKeys,
                                failures := db'.failures, sessions := db.sessions }
                              db)))))
                  m db
  ```
- `Rookery.webAct_delete_commits`: **A signed-in member's delete removes their post:** it commits `.deleted`, and only that post …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid postId : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {p : Rookery.Post},
    Rookery.SessionOpen config at_s n sid db →
      Eq (db.posts.get { fst := n, snd := postId }) (Option.some p) →
        Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.delete postId))
          (fun reply db' ↦
            And (Eq reply (Option.some Rookery.ActReply.deleted))
              (And (Eq (db'.posts.get { fst := n, snd := postId }) Option.none)
                (And
                  (∀ (k : Prod String Int64),
                    Ne k { fst := n, snd := postId } → Eq (db'.posts.get k) (db.posts.get k))
                  (And (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                    (Eq
                      { members := db'.members, posts := db.posts, follows := db'.follows,
                        windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                        sessions := db.sessions }
                      db)))))
          m db
  ```
- `Rookery.webAct_unfollow_commits`: **A signed-in member's unfollow removes the edge:** it commits `.unfollowed`, and only the edge …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.unfollow whom))
        (fun reply db' ↦
          And (Eq reply (Option.some Rookery.ActReply.unfollowed))
            (And (Eq (db'.follows.get { fst := n, snd := whom.val }) Option.none)
              (And
                (∀ (k : Prod String String),
                  Ne k { fst := n, snd := whom.val } → Eq (db'.follows.get k) (db.follows.get k))
                (And (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                  (Eq
                    { members := db'.members, posts := db'.posts, follows := db.follows,
                      windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                      sessions := db.sessions }
                    db)))))
        m db
  ```
- `Rookery.api_post_commits`: **A bot's first post is stored and recorded** (`postTxn_first`): with its token and a new …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        Ne mem.token 0 →
          instLTInt64.lt mem.lastSeq seq →
            Eq (db.apiKeys.get (Rookery.keyOf n seq)) Option.none →
              (∀ (id : Int64), Eq (db.posts.get { fst := n, snd := id }) Option.none) →
                Eq (db.windows.get n) Option.none →
                  instLTInt64.lt 0 config.maxPerWindow →
                    Lanes.Db.DbM.wpTotal
                      (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.post body))
                      (fun reply db' ↦
                        Exists fun id ↦
                          And (Eq reply (Rookery.ActReply.posted id))
                            (And
                              (Eq (db'.posts.get { fst := n, snd := id })
                                (Option.some
                                  { author := n, id := id, body := body.val, posted_s := at_s }))
                              (And
                                (∀ (k : Prod String Int64),
                                  Ne k { fst := n, snd := id } →
                                    Eq (db'.posts.get k) (db.posts.get k))
                                (And
                                  (Eq (db'.windows.get n)
                                    (Option.some { name := n, start_s := at_s, count := 1 }))
                                  (And
                                    (∀ (k : String),
                                      Ne k n → Eq (db'.windows.get k) (db.windows.get k))
                                    (And
                                      (Eq (db'.members.get n)
                                        (Option.some
                                          { name := mem.name, hash := mem.hash, bot := mem.bot,
                                            token := mem.token, lastSeq := seq }))
                                      (And
                                        (∀ (k : String),
                                          Ne k n → Eq (db'.members.get k) (db.members.get k))
                                        (And
                                          (Eq (db'.apiKeys.get (Rookery.keyOf n seq))
                                            (Option.some
                                              { key := Rookery.keyOf n seq,
                                                requestHash := (Rookery.Action.post body).text,
                                                answer :=
                                                  Rookery.apiKeysCodec.payload.encode
                                                    (Rookery.ActReply.posted id),
                                                created_at_ms := Int64.ofNat m.now_ms }))
                                          (And
                                            (∀ (k : String),
                                              Ne k (Rookery.keyOf n seq) →
                                                Ne k (Rookery.keyOf n mem.lastSeq) →
                                                  Eq (db'.apiKeys.get k) (db.apiKeys.get k))
                                            (Eq
                                              { members := db.members, posts := db.posts,
                                                follows := db'.follows, windows := db.windows,
                                                apiKeys := db.apiKeys, failures := db'.failures,
                                                sessions := db'.sessions }
                                              db))))))))))
                      m db
  ```
- `Rookery.api_follow_commits`: **A bot's follow is stored and recorded:** with its token and a new `seq`, following another …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        Ne mem.token 0 →
          instLTInt64.lt mem.lastSeq seq →
            Eq (db.apiKeys.get (Rookery.keyOf n seq)) Option.none →
              Ne whom.val n →
                Eq (db.members.get whom.val).isSome Bool.true →
                  Eq (db.follows.get { fst := n, snd := whom.val }) Option.none →
                    instLTNat.lt (db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval)
                        Rookery.maxFollowed →
                      Lanes.Db.DbM.wpTotal
                        (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.follow whom))
                        (fun reply db' ↦
                          And (Eq reply Rookery.ActReply.followed)
                            (And
                              (Eq (db'.follows.get { fst := n, snd := whom.val })
                                (Option.some { follower := n, followee := whom.val }))
                              (And
                                (∀ (k : Prod String String),
                                  Ne k { fst := n, snd := whom.val } →
                                    Eq (db'.follows.get k) (db.follows.get k))
                                (And
                                  (Eq (db'.members.get n)
                                    (Option.some
                                      { name := mem.name, hash := mem.hash, bot := mem.bot,
                                        token := mem.token, lastSeq := seq }))
                                  (And
                                    (∀ (k : String),
                                      Ne k n → Eq (db'.members.get k) (db.members.get k))
                                    (And
                                      (Eq (db'.apiKeys.get (Rookery.keyOf n seq))
                                        (Option.some
                                          { key := Rookery.keyOf n seq,
                                            requestHash := (Rookery.Action.follow whom).text,
                                            answer :=
                                              Rookery.apiKeysCodec.payload.encode
                                                Rookery.ActReply.followed,
                                            created_at_ms := Int64.ofNat m.now_ms }))
                                      (And
                                        (∀ (k : String),
                                          Ne k (Rookery.keyOf n seq) →
                                            Ne k (Rookery.keyOf n mem.lastSeq) →
                                              Eq (db'.apiKeys.get k) (db.apiKeys.get k))
                                        (Eq
                                          { members := db.members, posts := db'.posts,
                                            follows := db.follows, windows := db'.windows,
                                            apiKeys := db.apiKeys, failures := db'.failures,
                                            sessions := db'.sessions }
                                          db))))))))
                        m db
  ```
- `Rookery.api_delete_commits`: **A bot's delete removes its post and is recorded:** with its token and a new `seq` it commits …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq postId : Int64) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member} {p : Rookery.Post},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        Ne mem.token 0 →
          instLTInt64.lt mem.lastSeq seq →
            Eq (db.apiKeys.get (Rookery.keyOf n seq)) Option.none →
              Eq (db.posts.get { fst := n, snd := postId }) (Option.some p) →
                Lanes.Db.DbM.wpTotal
                  (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.delete postId))
                  (fun reply db' ↦
                    And (Eq reply Rookery.ActReply.deleted)
                      (And (Eq (db'.posts.get { fst := n, snd := postId }) Option.none)
                        (And
                          (∀ (k : Prod String Int64),
                            Ne k { fst := n, snd := postId } → Eq (db'.posts.get k) (db.posts.get k))
                          (And
                            (Eq (db'.members.get n)
                              (Option.some
                                { name := mem.name, hash := mem.hash, bot := mem.bot,
                                  token := mem.token, lastSeq := seq }))
                            (And (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                              (And
                                (Eq (db'.apiKeys.get (Rookery.keyOf n seq))
                                  (Option.some
                                    { key := Rookery.keyOf n seq,
                                      requestHash := (Rookery.Action.delete postId).text,
                                      answer :=
                                        Rookery.apiKeysCodec.payload.encode Rookery.ActReply.deleted,
                                      created_at_ms := Int64.ofNat m.now_ms }))
                                (And
                                  (∀ (k : String),
                                    Ne k (Rookery.keyOf n seq) →
                                      Ne k (Rookery.keyOf n mem.lastSeq) →
                                        Eq (db'.apiKeys.get k) (db.apiKeys.get k))
                                  (Eq
                                    { members := db.members, posts := db.posts,
                                      follows := db'.follows, windows := db'.windows,
                                      apiKeys := db.apiKeys, failures := db'.failures,
                                      sessions := db'.sessions }
                                    db))))))))
                  m db
  ```
- `Rookery.api_unfollow_commits`: **A bot's unfollow removes the edge and is recorded:** with its token and a new `seq` it …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (whom : Rookery.Name)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        Ne mem.token 0 →
          instLTInt64.lt mem.lastSeq seq →
            Eq (db.apiKeys.get (Rookery.keyOf n seq)) Option.none →
              Lanes.Db.DbM.wpTotal
                (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.unfollow whom))
                (fun reply db' ↦
                  And (Eq reply Rookery.ActReply.unfollowed)
                    (And (Eq (db'.follows.get { fst := n, snd := whom.val }) Option.none)
                      (And
                        (∀ (k : Prod String String),
                          Ne k { fst := n, snd := whom.val } →
                            Eq (db'.follows.get k) (db.follows.get k))
                        (And
                          (Eq (db'.members.get n)
                            (Option.some
                              { name := mem.name, hash := mem.hash, bot := mem.bot,
                                token := mem.token, lastSeq := seq }))
                          (And (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                            (And
                              (Eq (db'.apiKeys.get (Rookery.keyOf n seq))
                                (Option.some
                                  { key := Rookery.keyOf n seq,
                                    requestHash := (Rookery.Action.unfollow whom).text,
                                    answer :=
                                      Rookery.apiKeysCodec.payload.encode Rookery.ActReply.unfollowed,
                                    created_at_ms := Int64.ofNat m.now_ms }))
                              (And
                                (∀ (k : String),
                                  Ne k (Rookery.keyOf n seq) →
                                    Ne k (Rookery.keyOf n mem.lastSeq) →
                                      Eq (db'.apiKeys.get k) (db.apiKeys.get k))
                                (Eq
                                  { members := db.members, posts := db'.posts, follows := db.follows,
                                    windows := db'.windows, apiKeys := db.apiKeys,
                                    failures := db'.failures, sessions := db'.sessions }
                                  db))))))))
                m db
  ```
- `Rookery.logIn_commits_or_collides`: **A right password at an unlocked account logs in, or the drawn id collides.** On any database …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (rehash : Option String) (m : Lanes.Moment)
    {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        (∀ (r : Rookery.RookeryDb.failuresCodec.RowType),
            Eq (db.failures.get n) (Option.some r) →
              Eq (Lanes.Auth.Rows.Failures.isLocked config.failures r at_s) Bool.false) →
          Rookery.SessionsKeyed db →
            Lanes.Db.DbM.wpResult
              (Rookery.logInTxn config at_s n (Rookery.Checked.right mem.hash rehash))
              (fun res db' ↦
                Exists fun sid ↦
                  And (Eq res (Rookery.LogInResult.loggedIn sid at_s))
                    (And (Eq (db.sessions.get sid) Option.none)
                      (And
                        (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                          (r : Rookery.RookeryDb.sessionsCodec.RowType),
                          Eq (db'.sessions.get k) (Option.some r) →
                            Or (Eq (db.sessions.get k) (Option.some r))
                              (And (Eq k sid)
                                (Eq r { id := sid, user := n, started_s := at_s, used_s := at_s })))
                        (And
                          (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                            (r : Rookery.RookeryDb.sessionsCodec.RowType),
                            Eq (db.sessions.get k) (Option.some r) →
                              Ne r.user n → Eq (db'.sessions.get k) (Option.some r))
                          (And
                            (instLTNat.lt
                                (db.sessions.countWhere fun s ↦
                                  String.instLinearOrderPackage.beq s.user n)
                                config.maxSessions →
                              And
                                (Eq (db'.sessions.get sid)
                                  (Option.some
                                    { id := sid, user := n, started_s := at_s, used_s := at_s }))
                                (∀ (k : Int64),
                                  Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k)))
                            (And
                              (Eq (db'.members.get n)
                                (Option.some
                                  { name := mem.name, hash := rehash.getD mem.hash, bot := mem.bot,
                                    token := mem.token, lastSeq := mem.lastSeq }))
                              (And
                                (∀ (k : String), Ne k n → Eq (db'.members.get k) (db.members.get k))
                                (And
                                  (∀ (k : String),
                                    Ne k n → Eq (db'.failures.get k) (db.failures.get k))
                                  (Eq
                                    { members := db.members, posts := db'.posts,
                                      follows := db'.follows, windows := db'.windows,
                                      apiKeys := db'.apiKeys, failures := db.failures,
                                      sessions := db.sessions }
                                    db)))))))))
              (fun e ↦ Eq e Rookery.RookeryError.idCollision) m db
  ```
- `Rookery.webAct_post_commits_or_collides`: **A signed-in member's post under the rate limit is stored, or the drawn id collides.** On any …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (sid : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Eq (db.members.get n).isSome Bool.true →
        instLTNat.lt (Rookery.windowAt config at_s n db).snd config.maxPerWindow.toInt.toNat →
          Lanes.Db.DbM.wpResult (Rookery.webActTxn config at_s n sid (Rookery.Action.post body))
            (fun reply db' ↦
              Exists fun id ↦
                And (Eq reply (Option.some (Rookery.ActReply.posted id)))
                  (And (Eq (db.posts.get { fst := n, snd := id }) Option.none)
                    (And
                      (Eq (db'.posts.get { fst := n, snd := id })
                        (Option.some { author := n, id := id, body := body.val, posted_s := at_s }))
                      (And
                        (∀ (k : Prod String Int64),
                          Ne k { fst := n, snd := id } → Eq (db'.posts.get k) (db.posts.get k))
                        (And
                          (Eq (db'.windows.get n)
                            (Option.some (Rookery.windowAfter config at_s n db)))
                          (And (∀ (k : String), Ne k n → Eq (db'.windows.get k) (db.windows.get k))
                            (And
                              (∀ (k : Int64), Ne k sid → Eq (db'.sessions.get k) (db.sessions.get k))
                              (Eq
                                { members := db'.members, posts := db.posts, follows := db'.follows,
                                  windows := db.windows, apiKeys := db'.apiKeys,
                                  failures := db'.failures, sessions := db.sessions }
                                db))))))))
            (fun e ↦ Eq e Rookery.RookeryError.idCollision) m db
  ```
- `Rookery.api_post_commits_or_collides`: **A bot's post under the rate limit is stored and recorded, or the drawn id collides.** On any …
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : String) (seq : Int64) (body : Rookery.Body)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Eq (db.members.get n) (Option.some mem) →
      Eq mem.name n →
        Ne mem.token 0 →
          instLTInt64.lt mem.lastSeq seq →
            Eq (db.apiKeys.get (Rookery.keyOf n seq)) Option.none →
              instLTNat.lt (Rookery.windowAt config at_s n db).snd config.maxPerWindow.toInt.toNat →
                Lanes.Db.DbM.wpResult
                  (Rookery.apiTxn config at_s n mem.token seq (Rookery.Action.post body))
                  (fun reply db' ↦
                    Exists fun id ↦
                      And (Eq reply (Rookery.ActReply.posted id))
                        (And (Eq (db.posts.get { fst := n, snd := id }) Option.none)
                          (And
                            (Eq (db'.posts.get { fst := n, snd := id })
                              (Option.some
                                { author := n, id := id, body := body.val, posted_s := at_s }))
                            (And
                              (∀ (k : Prod String Int64),
                                Ne k { fst := n, snd := id } → Eq (db'.posts.get k) (db.posts.get k))
                              (And
                                (Eq (db'.windows.get n)
                                  (Option.some (Rookery.windowAfter config at_s n db)))
                                (And
                                  (∀ (k : String), Ne k n → Eq (db'.windows.get k) (db.windows.get k))
                                  (And
                                    (Eq (db'.members.get n)
                                      (Option.some
                                        { name := mem.name, hash := mem.hash, bot := mem.bot,
                                          token := mem.token, lastSeq := seq }))
                                    (And
                                      (∀ (k : String),
                                        Ne k n → Eq (db'.members.get k) (db.members.get k))
                                      (And
                                        (Eq (db'.apiKeys.get (Rookery.keyOf n seq))
                                          (Option.some
                                            { key := Rookery.keyOf n seq,
                                              requestHash := (Rookery.Action.post body).text,
                                              answer :=
                                                Rookery.apiKeysCodec.payload.encode
                                                  (Rookery.ActReply.posted id),
                                              created_at_ms := Int64.ofNat m.now_ms }))
                                        (And
                                          (∀ (k : String),
                                            Ne k (Rookery.keyOf n seq) →
                                              Ne k (Rookery.keyOf n mem.lastSeq) →
                                                Eq (db'.apiKeys.get k) (db.apiKeys.get k))
                                          (Eq
                                            { members := db.members, posts := db.posts,
                                              follows := db'.follows, windows := db.windows,
                                              apiKeys := db.apiKeys, failures := db'.failures,
                                              sessions := db'.sessions }
                                            db)))))))))))
                  (fun e ↦ Eq e Rookery.RookeryError.idCollision) m db
  ```
- `Rookery.timeline_confidential`: **Read confidentiality on `GET /timeline` (`Rookery.timeline_confidential`).** Across any two …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (Eq req.method Rookery.Web.Routes.timeline.method)
        Rookery.timeline_confidential._auto_1 →
      autoParam (Eq req.path (Rookery.Web.Routes.timeline.path.print Unit.unit))
          Rookery.timeline_confidential._auto_3 →
        autoParam (Eq (lb₁.router Empty Empty) (Rookery.Web.router config s))
            Rookery.timeline_confidential._auto_5 →
          autoParam (Eq (lb₂.router Empty Empty) (Rookery.Web.router config s))
              Rookery.timeline_confidential._auto_7 →
            autoParam (Eq (lb₁.now_ms Empty Empty) (lb₂.now_ms Empty Empty))
                Rookery.timeline_confidential._auto_9 →
              autoParam (Eq (lb₁.rngCounter Empty Empty) (lb₂.rngCounter Empty Empty))
                  Rookery.timeline_confidential._auto_11 →
                autoParam (Eq (lb₁.nextCall Empty Empty) (lb₂.nextCall Empty Empty))
                    Rookery.timeline_confidential._auto_13 →
                  autoParam (Eq (lb₁.runCall Empty Empty) (lb₂.runCall Empty Empty))
                      Rookery.timeline_confidential._auto_15 →
                    autoParam (Eq (lb₁.mint Empty Empty) (lb₂.mint Empty Empty))
                        Rookery.timeline_confidential._auto_17 →
                      autoParam
                          (∀ {β : Type} (m : Lanes.Moment)
                            (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                            Eq (lb₁.runQuery Empty Empty m (lb₁.db Empty Empty) q)
                              (Rookery.profile_confidential.match_21
                                (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                (Lanes.Db.DbM.runQuery q m (lb₁.db Empty Empty))
                                (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                          Rookery.timeline_confidential._auto_19 →
                        autoParam
                            (∀ {β : Type} (m : Lanes.Moment)
                              (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                              Eq (lb₂.runQuery Empty Empty m (lb₂.db Empty Empty) q)
                                (Rookery.profile_confidential.match_21
                                  (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                  (Lanes.Db.DbM.runQuery q m (lb₂.db Empty Empty))
                                  (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                            Rookery.timeline_confidential._auto_21 →
                          (∀ (me : Lanes.Http.AuthenticatedAs Rookery.Web.BrowserUser),
                              Eq
                                  ((Rookery.Web.browserAuth s).authenticate
                                    (Rookery.arriving (lb₁.now_ms Empty Empty) req))
                                  (Option.some me) →
                                And
                                  (Eq ((lb₁.db Empty Empty).sessions.get me.user.session)
                                    ((lb₂.db Empty Empty).sessions.get me.user.session))
                                  (Rookery.SameTimeline me.user.name.val (lb₁.db Empty Empty)
                                    (lb₂.db Empty Empty))) →
                            Eq (lb₁.send req).snd (lb₂.send req).snd
  ```
- `Rookery.api_timeline_confidential`: **Read confidentiality on `GET /api/timeline` (`Rookery.api_timeline_confidential`).** As …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (Eq req.method Rookery.Web.Routes.apiTimeline.method)
        Rookery.api_timeline_confidential._auto_1 →
      autoParam
          (Eq req.path
            (((Rookery.Web.apiSubRouter config s).under Rookery.Web.Routes.apiTimeline).path.print
              Unit.unit))
          Rookery.api_timeline_confidential._auto_3 →
        autoParam (Eq (lb₁.router Empty Empty) (Rookery.Web.router config s))
            Rookery.api_timeline_confidential._auto_5 →
          autoParam (Eq (lb₂.router Empty Empty) (Rookery.Web.router config s))
              Rookery.api_timeline_confidential._auto_7 →
            autoParam (Eq (lb₁.now_ms Empty Empty) (lb₂.now_ms Empty Empty))
                Rookery.api_timeline_confidential._auto_9 →
              autoParam (Eq (lb₁.rngCounter Empty Empty) (lb₂.rngCounter Empty Empty))
                  Rookery.api_timeline_confidential._auto_11 →
                autoParam (Eq (lb₁.nextCall Empty Empty) (lb₂.nextCall Empty Empty))
                    Rookery.api_timeline_confidential._auto_13 →
                  autoParam (Eq (lb₁.runCall Empty Empty) (lb₂.runCall Empty Empty))
                      Rookery.api_timeline_confidential._auto_15 →
                    autoParam (Eq (lb₁.mint Empty Empty) (lb₂.mint Empty Empty))
                        Rookery.api_timeline_confidential._auto_17 →
                      autoParam
                          (∀ {β : Type} (m : Lanes.Moment)
                            (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                            Eq (lb₁.runQuery Empty Empty m (lb₁.db Empty Empty) q)
                              (Rookery.profile_confidential.match_21
                                (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                (Lanes.Db.DbM.runQuery q m (lb₁.db Empty Empty))
                                (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                          Rookery.api_timeline_confidential._auto_19 →
                        autoParam
                            (∀ {β : Type} (m : Lanes.Moment)
                              (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                              Eq (lb₂.runQuery Empty Empty m (lb₂.db Empty Empty) q)
                                (Rookery.profile_confidential.match_21
                                  (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                  (Lanes.Db.DbM.runQuery q m (lb₂.db Empty Empty))
                                  (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                            Rookery.api_timeline_confidential._auto_21 →
                          (∀ (me : Lanes.Http.AuthenticatedAs Rookery.Web.BotUser),
                              Eq
                                  ((Rookery.Web.apiAuthScheme s).authenticate
                                    (Rookery.arriving (lb₁.now_ms Empty Empty) req))
                                  (Option.some me) →
                                And
                                  (Eq ((lb₁.db Empty Empty).members.get me.user.name.val)
                                    ((lb₂.db Empty Empty).members.get me.user.name.val))
                                  (Rookery.SameTimeline me.user.name.val (lb₁.db Empty Empty)
                                    (lb₂.db Empty Empty))) →
                            Eq (lb₁.send req).snd (lb₂.send req).snd
  ```
- `Rookery.api_profile_confidential`: **Read confidentiality on `GET /api/u/<slug>` (`Rookery.api_profile_confidential`).** As …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (Eq req.method Rookery.Web.Routes.apiProfile.method)
        Rookery.api_profile_confidential._auto_1 →
      autoParam
          (Eq req.path
            (((Rookery.Web.apiSubRouter config s).under Rookery.Web.Routes.apiProfile).path.print
              slug))
          Rookery.api_profile_confidential._auto_3 →
        autoParam (Eq (lb₁.router Empty Empty) (Rookery.Web.router config s))
            Rookery.api_profile_confidential._auto_5 →
          autoParam (Eq (lb₂.router Empty Empty) (Rookery.Web.router config s))
              Rookery.api_profile_confidential._auto_7 →
            autoParam (Eq (lb₁.now_ms Empty Empty) (lb₂.now_ms Empty Empty))
                Rookery.api_profile_confidential._auto_9 →
              autoParam (Eq (lb₁.rngCounter Empty Empty) (lb₂.rngCounter Empty Empty))
                  Rookery.api_profile_confidential._auto_11 →
                autoParam (Eq (lb₁.nextCall Empty Empty) (lb₂.nextCall Empty Empty))
                    Rookery.api_profile_confidential._auto_13 →
                  autoParam (Eq (lb₁.runCall Empty Empty) (lb₂.runCall Empty Empty))
                      Rookery.api_profile_confidential._auto_15 →
                    autoParam (Eq (lb₁.mint Empty Empty) (lb₂.mint Empty Empty))
                        Rookery.api_profile_confidential._auto_17 →
                      autoParam
                          (∀ {β : Type} (m : Lanes.Moment)
                            (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                            Eq (lb₁.runQuery Empty Empty m (lb₁.db Empty Empty) q)
                              (Rookery.profile_confidential.match_21
                                (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                (Lanes.Db.DbM.runQuery q m (lb₁.db Empty Empty))
                                (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                          Rookery.api_profile_confidential._auto_19 →
                        autoParam
                            (∀ {β : Type} (m : Lanes.Moment)
                              (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                              Eq (lb₂.runQuery Empty Empty m (lb₂.db Empty Empty) q)
                                (Rookery.profile_confidential.match_21
                                  (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                  (Lanes.Db.DbM.runQuery q m (lb₂.db Empty Empty))
                                  (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                            Rookery.api_profile_confidential._auto_21 →
                          (∀ (name : Rookery.Name),
                              Eq (Rookery.Name.ofString? slug.text) (Option.some name) →
                                Eq ((lb₁.db Empty Empty).members.get name.val)
                                  ((lb₂.db Empty Empty).members.get name.val)) →
                            (∀ (name : Rookery.Name),
                                Eq (Rookery.Name.ofString? slug.text) (Option.some name) →
                                  Eq
                                    ((lb₁.db Empty Empty).posts.filter fun x ↦
                                      String.instLinearOrderPackage.beq x.author name.val)
                                    ((lb₂.db Empty Empty).posts.filter fun x ↦
                                      String.instLinearOrderPackage.beq x.author name.val)) →
                              Eq (lb₁.send req).snd (lb₂.send req).snd
  ```
- `Rookery.profile_posts_confidential`: **Read confidentiality on `GET /u/<slug>/posts` (`Rookery.profile_posts_confidential`).** The …
  ```lean
  ∀ (config : Rookery.Config) (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (slug : Lanes.Http.Slug) (req : Lanes.Http.Request),
    autoParam (Eq req.method Rookery.Web.Routes.profilePosts.method)
        Rookery.profile_posts_confidential._auto_1 →
      autoParam (Eq req.path (Rookery.Web.Routes.profilePosts.path.print slug))
          Rookery.profile_posts_confidential._auto_3 →
        autoParam (Eq (lb₁.router Empty Empty) (Rookery.Web.router config s))
            Rookery.profile_posts_confidential._auto_5 →
          autoParam (Eq (lb₂.router Empty Empty) (Rookery.Web.router config s))
              Rookery.profile_posts_confidential._auto_7 →
            autoParam (Eq (lb₁.now_ms Empty Empty) (lb₂.now_ms Empty Empty))
                Rookery.profile_posts_confidential._auto_9 →
              autoParam (Eq (lb₁.rngCounter Empty Empty) (lb₂.rngCounter Empty Empty))
                  Rookery.profile_posts_confidential._auto_11 →
                autoParam (Eq (lb₁.nextCall Empty Empty) (lb₂.nextCall Empty Empty))
                    Rookery.profile_posts_confidential._auto_13 →
                  autoParam (Eq (lb₁.runCall Empty Empty) (lb₂.runCall Empty Empty))
                      Rookery.profile_posts_confidential._auto_15 →
                    autoParam (Eq (lb₁.mint Empty Empty) (lb₂.mint Empty Empty))
                        Rookery.profile_posts_confidential._auto_17 →
                      autoParam
                          (∀ {β : Type} (m : Lanes.Moment)
                            (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                            Eq (lb₁.runQuery Empty Empty m (lb₁.db Empty Empty) q)
                              (Rookery.profile_confidential.match_21
                                (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                (Lanes.Db.DbM.runQuery q m (lb₁.db Empty Empty))
                                (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                          Rookery.profile_posts_confidential._auto_19 →
                        autoParam
                            (∀ {β : Type} (m : Lanes.Moment)
                              (q : Lanes.Db.QueryM Rookery.RookeryDb Rookery.RookeryError β),
                              Eq (lb₂.runQuery Empty Empty m (lb₂.db Empty Empty) q)
                                (Rookery.profile_confidential.match_21
                                  (fun x ↦ Lanes.Db.Outcome Rookery.RookeryError β)
                                  (Lanes.Db.DbM.runQuery q m (lb₂.db Empty Empty))
                                  (fun a ↦ Lanes.Db.Outcome.ok a) fun e ↦ Lanes.Db.Outcome.aborted e))
                            Rookery.profile_posts_confidential._auto_21 →
                          (∀ (name : Rookery.Name),
                              Eq (Rookery.Name.ofString? slug.text) (Option.some name) →
                                Eq
                                  ((lb₁.db Empty Empty).posts.filter fun x ↦
                                    String.instLinearOrderPackage.beq x.author name.val)
                                  ((lb₂.db Empty Empty).posts.filter fun x ↦
                                    String.instLinearOrderPackage.beq x.author name.val)) →
                            Eq (lb₁.send req).snd (lb₂.send req).snd
  ```

## 5. The application's propositions those statements name
- `Rookery.Valid`: Full domain invariant: bounds, `posts` and `follows` foreign keys, and keyed `members` and `sessions`.
  ```lean
  fun config db ↦
    And (Rookery.Bounded config db)
      (And (Rookery.PostsForeignKey db)
        (And (Rookery.FollowsForeignKey db)
          (And (Rookery.MembersKeyed db) (Rookery.SessionsKeyed db))))
  ```
- `Rookery.Bounded`: Combined rate-limit and failed-login bounds.
  ```lean
  fun config db ↦ And (Rookery.WindowsWithin config db) (Rookery.FailuresBounded config db)
  ```
- `Rookery.PostsForeignKey`: Every post's author exists in `members`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.postsCodec.KeyType) (p : Rookery.RookeryDb.postsCodec.RowType),
      Eq (db.posts.get k) (Option.some p) → Eq (db.members.get p.author).isSome Bool.true
  ```
- `Rookery.FollowsForeignKey`: Both follower and followee of every follow edge exist in `members`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.followsCodec.KeyType) (f : Rookery.RookeryDb.followsCodec.RowType),
      Eq (db.follows.get k) (Option.some f) →
        And (Eq (db.members.get f.follower).isSome Bool.true)
          (Eq (db.members.get f.followee).isSome Bool.true)
  ```
- `Rookery.SessionOpen`: Session `sid` is `n`'s and open at `at_s`: stored under its own id, neither idle nor too old.
  ```lean
  fun config at_s n sid db ↦
    Exists fun r ↦
      And (Eq (db.sessions.get sid) (Option.some r))
        (And (Eq r.id sid)
          (And (Eq r.user n)
            (Eq
              (Lanes.Auth.Rows.Sessions.SessionRow.live config.sessions r
                (instMaxInt64.max at_s r.used_s))
              Bool.true)))
  ```
- `Rookery.SessionsKeyed`: Every session row is stored under its own `id`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType) (s : Rookery.RookeryDb.sessionsCodec.RowType),
      Eq (db.sessions.get k) (Option.some s) → Eq s.id k
  ```
- `Rookery.MembersKeyed`: Every member row is stored under its own `name`.
  ```lean
  fun db ↦
    ∀ (k : Rookery.RookeryDb.membersCodec.KeyType) (m : Rookery.RookeryDb.membersCodec.RowType),
      Eq (db.members.get k) (Option.some m) → Eq m.name k
  ```
- `Rookery.WindowsWithin`: No rate-limit window holds more than `maxPerWindow` posts.
  ```lean
  fun config db ↦
    ∀ (k : Rookery.RookeryDb.windowsCodec.KeyType) (w : Rookery.RookeryDb.windowsCodec.RowType),
      Eq (db.windows.get k) (Option.some w) → Rookery.Window.Within config w
  ```
- `Rookery.FailuresBounded`: No account holds more than `maxFailures` failed log-ins, and reaching the limit sets `locked`.
  ```lean
  fun config db ↦
    ∀ (u : Rookery.RookeryDb.failuresCodec.KeyType) (r : Rookery.RookeryDb.failuresCodec.RowType),
      Eq (db.failures.get u) (Option.some r) →
        Lanes.Auth.Attempts.Bounded config.maxFailures.toInt.toNat
          (Lanes.Auth.Rows.AttemptsRow.attempts r)
  ```
- `Rookery.Window.Within`: A rate-limit window holds at most `maxPerWindow` posts.
  ```lean
  fun config w ↦ Int.instLEInt.le w.count.toInt config.maxPerWindow.toInt
  ```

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
