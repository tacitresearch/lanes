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
- `Rookery.newTokenTxn`: commits by `Rookery.newToken_commits`, `Rookery.newToken_person`
- `Rookery.pruneFailures`: commits by `Rookery.pruneFailures_takes`
- `Rookery.signUpTxn`: commits by `Rookery.signUp_commits`
- `Rookery.webActTxn`: commits by `Rookery.webAct_post_commits`, `Rookery.webAct_follow_commits`, `Rookery.webAct_delete_commits`, `Rookery.webAct_unfollow_commits`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Rookery.Web.router` (`Rookery/Web/Router.lean`)
  - GET `/style.css` (`assets`): anonymous, cache headers left to handler
  - GET `/` (`home`): login optional, cache headers left to handler
  - GET `/login` (`login-page`): login optional, cache headers left to handler
  - POST `/signup` (`signup`): login optional, CSRF checked, cache headers left to handler
  - POST `/login` (`login`): login optional, CSRF checked, cache headers left to handler
  - POST `/logout` (`logout`): login required, CSRF checked, cache headers left to handler
  - POST `/token` (`token`): login required, CSRF checked, cache headers left to handler
  - POST `/post` (`post`): login required, CSRF checked, cache headers left to handler
  - POST `/delete` (`delete`): login required, CSRF checked, cache headers left to handler
  - POST `/follow` (`follow`): login required, CSRF checked, cache headers left to handler
  - POST `/unfollow` (`unfollow`): login required, CSRF checked, cache headers left to handler
  - GET `/u/:any` (`profile`): login optional, cache headers left to handler
  - GET `/api/timeline` (`api-timeline`): login required, cache headers left to handler
  - POST `/api/post` (`api-post`): login required, CSRF check off, cache headers left to handler
  - POST `/api/delete` (`api-delete`): login required, CSRF check off, cache headers left to handler
  - POST `/api/follow` (`api-follow`): login required, CSRF check off, cache headers left to handler
  - POST `/api/unfollow` (`api-unfollow`): login required, CSRF check off, cache headers left to handler
  - GET `/api/u/:any` (`api-profile`): anonymous, cache headers left to handler
  - Auth scheme in `Rookery.Web.apiSubRouter`: `Rookery.Web.apiAuth`
  - Auth scheme in `Rookery.Web.browserSubRouter`: `Rookery.Web.browserAuth`
  - Process memory: none

## 4. Gated theorems (statements, without proofs)
- `Rookery.others_kept`: **A command changes only its account's rows.** A command that commits leaves every other account's rows as they were, in the six tables of accounts, and every failed log-in row but its visitor's when it is a log-in, and every one when it is not.
  ```lean
  ∀ (config : Rookery.Config) {β : Type} (c : Rookery.Cmd β) (m : Lanes.Moment) (ids : Nat → Int64)
    (i i' : Nat) {db db' : Rookery.RookeryDb} {r : β},
    Rookery.Valid config db →
      Lanes.Db.DbM.run ((Rookery.cmdHandler config).run c) m ids i db = Except.ok (r, db', i') →
        Rookery.SameOthers c.name c.op.visitor? db db'
  ```
- `Rookery.valid_always`: **`Valid` always holds.** Every raw database the store reaches, running as SQL any transaction rookery writes with (`writes`), with retries, aborts, commits not answered and crashes, stores a `Valid` `RookeryDb`: windows and failed log-ins within their bounds, posts and follows naming accounts, and `members` and `sessions` keyed by their rows.
  ```lean
  ∀ (config : Rookery.Config), (Rookery.writes config).Always (Rookery.Valid config)
  ```
- `Rookery.valid_served`: **`Valid` holds of the service.** In every state `Check.Service.model` reaches of tasks that are requests through `Web.router`, whatever the requests and whatever salts `randomBytes` draws: no window holds more than `maxPerWindow` posts, no account more than `maxFailures` failed log-ins, and every post and follow names members. Every interleaving of the tasks' steps is a run, with crashes, store calls failed or not answered that commit late or never, and moves of the clock.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X]
    (app : Lanes.Check.Service.Setup X Rookery.RookeryDb Rookery.RookeryError Unit Unit R D OE)
    (settings : Rookery.Web.Settings),
    Rookery.Valid settings.config app.db →
      (∀ (x : X),
          ∃ observe request draws, app.task x = Rookery.route settings observe request draws) →
        autoParam (app.taskAt = none) Rookery.valid_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Rookery.Valid settings.config s.db
  ```
- `Rookery.cmd_preserves`: Every command keeps `Valid`.
  ```lean
  ∀ (config : Rookery.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Rookery.cmdHandler config).run) (Rookery.Valid config)
  ```
- `Rookery.first_keeps`: The empty database, which rookery starts from, is `Valid`.
  ```lean
  ∀ (config : Rookery.Config), Rookery.Valid config Rookery.RookeryDb.empty
  ```
- `Rookery.logIn_against`: Log-in hash binding: a committing `logInTxn` read for `n` the exact hash `checked.stored`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (visitor : Rookery.Visitor)
    (checked : Rookery.Checked) (m : Lanes.Moment) (ids : Nat → Int64) (i i' : Nat)
    {db db' : Rookery.RookeryDb} {r : Rookery.LogInResult},
    Lanes.Db.DbM.run (Rookery.logInTxn config at_s n visitor checked) m ids i db =
        Except.ok (r, db', i') →
      Option.map (fun x ↦ x.hash) (db.members.get n) = checked.stored
  ```
- `Rookery.logIn_locked`: **A visitor locked out is refused.** A log-in from a visitor whose window holds `maxFailures` failures at `at_s` (`FailedLogIns.locked`) that commits answers `.refused .locked` and writes nothing, whatever the password and the account: the lock is the visitor's, not the account's.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (visitor : Rookery.Visitor)
    (checked : Rookery.Checked) (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.FailedLogIns.locked config at_s (db.failures.get visitor.key) = true →
      Lanes.Db.DbM.wp (Rookery.logInTxn config at_s n visitor checked)
        (fun res db' ↦ res = Rookery.LogInResult.refused Rookery.LogInRefusal.locked ∧ db' = db) m db
  ```
- `Rookery.logIn_right_keeps_failures`: **A right password counts nothing and clears nothing.** A log-in whose password was right that commits a session leaves every row of the failures table as it was, so that a visitor who logs in to an account of its own between guesses at another's keeps its count.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (visitor : Rookery.Visitor)
    (stored : Rookery.PasswordHash) (rehash : Option Rookery.PasswordHash) (m : Lanes.Moment)
    {db : Rookery.RookeryDb},
    Rookery.Valid config db →
      Lanes.Db.DbM.wp (Rookery.logInTxn config at_s n visitor (Rookery.Checked.right stored rehash))
        (fun res db' ↦
          (match res with
              | Rookery.LogInResult.loggedIn opened => true
              | x => false) =
              true →
            ∀ (k : Rookery.RookeryDb.failuresCodec.KeyType), db'.failures.get k = db.failures.get k)
        m db
  ```
- `Rookery.pruneFailures_preserves`: The prune of failed log-ins keeps `Valid`: it only takes rows off.
  ```lean
  ∀ (config : Rookery.Config) (cutoff_ms : Int64),
    Lanes.Db.DbM.Preserves (Rookery.pruneFailures cutoff_ms) (Rookery.Valid config)
  ```
- `Rookery.pruneFailures_takes`: **The prune takes off exactly the windows begun before its cutoff**: a visitor's row stays when its window began at the cutoff's second or after, and every other table is as it was.
  ```lean
  ∀ (cutoff_ms : Int64) {m : Lanes.Moment} {db : Rookery.RookeryDb},
    Lanes.Db.DbM.wpTotal (Rookery.pruneFailures cutoff_ms)
      (fun x db' ↦
        (∀ (k : Rookery.RookeryDb.failuresCodec.KeyType),
            db'.failures.get k =
              Option.filter (fun r ↦ !decide (r.start_s < cutoff_ms / 1000)) (db.failures.get k)) ∧
          { members := db'.members, posts := db'.posts, follows := db'.follows,
              windows := db'.windows, apiKeys := db'.apiKeys, failures := db.failures,
              sessions := db'.sessions } =
            db)
      m db
  ```
- `Rookery.pruneSessions_preserves`: The prune of ended sessions keeps `Valid`: it only takes rows off.
  ```lean
  ∀ (config : Rookery.Config) (cutoff_s : Int64),
    Lanes.Db.DbM.Preserves
      (Lanes.Auth.Rows.Sessions.pruneBefore Rookery.RookeryDb.sessionsRef cutoff_s ⋯ ⋯ ⋯)
      (Rookery.Valid config)
  ```
- `Rookery.pruneSessions_takes`: **The session prune takes off exactly the sessions begun before `cutoff_s`**, leaving every other table as it was.
  ```lean
  ∀ (cutoff_s : Int64) {m : Lanes.Moment} {db : Rookery.RookeryDb},
    Lanes.Db.DbM.wpTotal
      (Lanes.Auth.Rows.Sessions.pruneBefore Rookery.RookeryDb.sessionsRef cutoff_s ⋯ ⋯ ⋯)
      (fun x db' ↦
        (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType),
            db'.sessions.get k =
              Option.filter (fun r ↦ !decide (r.started_s < cutoff_s)) (db.sessions.get k)) ∧
          { members := db'.members, posts := db'.posts, follows := db'.follows,
              windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
              sessions := db.sessions } =
            db)
      m db
  ```
- `Rookery.writes_prunes_sessions`: **Ended sessions are pruned**: `writes` holds the library's prune of the sessions begun before its cutoff, kept `Config.session_s`, past which a session lets no one in (`Auth.Rows.Sessions.pruneBefore_takes_ended`).
  ```lean
  ∀ (config : Rookery.Config),
    ∃ p,
      p ∈ (Rookery.writes config).prunes ∧
        p.retention_ms = config.session_s * 1000 ∧
          ∀ (cutoff_ms : Int64),
            p.run cutoff_ms =
              Lanes.Auth.Rows.Sessions.pruneBefore Rookery.RookeryDb.sessionsRef (cutoff_ms / 1000) ⋯
                ⋯ ⋯
  ```
- `Rookery.logInAgainst_current`: **A stale check opens no session.** Whatever the log-in route commits once it has read the stored hash, as the endpoint runs it under any error formatter, it commits on a database where the member's hash is still the one read: the one the password was checked against.
  ```lean
  ∀ {R : Type} (draws : List ByteArray)
    (cx : Rookery.Web.BrowserIn Unit Unit Lanes.Http.Access.optional) (name : Rookery.Name)
    (password : String) (stored : Option Rookery.PasswordHash) (observe : Lanes.Http.Response → R)
    (formatError : Lanes.Http.Request → Nat → String → Lanes.Http.Response),
    Lanes.Check.Service.NoCalls
      (fun {x} t ↦
        ∀ (m : Lanes.Moment) (ids : Nat → Int64) (i : Nat) (db : Rookery.RookeryDb) (r : x)
          (db' : Rookery.RookeryDb) (i' : Nat),
          Lanes.Db.DbM.run t m ids i db = Except.ok (r, db', i') →
            Option.map (fun x ↦ x.hash) (db.members.get name) = stored)
      ((Rookery.routes cx.env.config draws).task observe
        (Lanes.Http.HandlerM.answer formatError cx.request
          (Rookery.Web.logInAgainst cx name password stored)))
  ```
- `Rookery.signUp_stores_hash`: **A password is hashed before it is stored.** Whatever the sign-up handler commits, as the endpoint runs it under any error formatter, each member row it adds or changes holds the Argon2id encoding, under the drawn salt, of the request's password field as sent.
  ```lean
  ∀ {R : Type} (draws : List ByteArray)
    (cx : Rookery.Web.BrowserIn Unit Unit Lanes.Http.Access.optional)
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
                    cx.request.field? "password" = some password ∧
                      cx.env.password.hash salt.val ⋯ password = some phc ∧
                        row.hash = Rookery.PasswordHash.ofPhc phc)
      ((Rookery.routes cx.env.config draws).task observe
        (Lanes.Http.HandlerM.answer formatError cx.request (Rookery.Web.signUp cx)))
  ```
- `Rookery.check_stored`: What the check says of a password is about the hash it was given, and a hash it says to store is the password's Argon2id encoding.
  ```lean
  ∀ (s : Rookery.Web.Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option Rookery.PasswordHash),
    (Rookery.Web.check s salt h password stored).stored = stored ∧
      ∀ (hash again : Rookery.PasswordHash),
        Rookery.Web.check s salt h password stored = Rookery.Checked.right hash (some again) →
          ∃ phc, s.password.hash salt h password = some phc ∧ again = Rookery.PasswordHash.ofPhc phc
  ```
- `Rookery.api_again`: Idempotent API replay: replaying a committed `apiChangeTxn` for `(n, seq, op)` on the database that commit left (`db'`) returns the recorded answer without modifying it. Only that immediate replay is covered: a replay after other commits, even with the key's row unchanged, is not, and once a later `seq` acts, this one's key is dropped and `apiTxn` refuses it as stale.
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : Rookery.Name) (mem mem' : Rookery.Member)
    (seq : Rookery.Seq) (op : Rookery.Action) (m m' : Lanes.Moment) (ids ids' : Nat → Int64)
    (i i' i₂ : Nat) {db db' : Rookery.RookeryDb} {rem : Rookery.ActReply},
    Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db =
        Except.ok (rem, db', i') →
      Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op) m' ids' i₂ db' =
        Except.ok (rem, db', i₂)
  ```
- `Rookery.api_reused`: Idempotency key reuse rejection: running `apiChangeTxn` under a committed `(n, seq)` for an action `op'` with `op'.text ≠ op.text` aborts with `.reusedSeq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s at_s' : Int64) (n : Rookery.Name) (mem mem' : Rookery.Member)
    (seq : Rookery.Seq) (op op' : Rookery.Action),
    op'.text ≠ op.text →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Rookery.RookeryDb}
        {rem : Rookery.ActReply},
        Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s n mem seq op) m ids i db =
            Except.ok (rem, db', i') →
          Lanes.Db.DbM.run (Rookery.apiChangeTxn config at_s' n mem' seq op') m' ids' i₂ db' =
            Except.error Rookery.RookeryError.reusedSeq
  ```
- `Rookery.Web.router_requires_auth`: Unauthenticated requests to any protected browser or API route (any route with `auth = .required`) return `.done` (zero DB/crypto/ext effects).
  ```lean
  ∀ (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    (∀ (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
        ep ∈ Lanes.Http.Router.endpoints (Rookery.Web.router s) →
          ∀ (r : Lanes.Http.Request),
            (r = Lanes.Http.Router.normalizeReq (Rookery.Web.router s) req ∨
                req.method = Lanes.Http.Method.head ∧
                  r =
                    have __src := Lanes.Http.Router.normalizeReq (Rookery.Web.router s) req;
                    { method := Lanes.Http.Method.get, path := __src.path, query := __src.query,
                      headers := __src.headers, body := __src.body, arrived_ms := __src.arrived_ms,
                      peerAddr := __src.peerAddr, parsedMultipart := __src.parsedMultipart }) →
              ep.matchesReq r = true → ep.auth = Lanes.Http.AuthMode.required) →
      (Rookery.Web.browserAuth s).verify (req.arrived_ms / 1000) req = none →
        (Rookery.Web.apiAuth s).verify (req.arrived_ms / 1000) req = none →
          Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router s) req) = true
  ```
- `Rookery.Web.router_enforces_csrf`: **Every state-changing form needs its origin and its session's token (`Rookery.Web.router_enforces_csrf`).** A request of a mutating method to any of the browser's routes (none under `/api`) is answered before the database, the password work or any outside call when it is not of the page's origin (`Request.sameOrigin`), or when its cookie names a session and the form token it supplies is not that session's (`Auth.checkForm`), or it supplies none. No route is named: each endpoint a mutating method reaches checks CSRF, a fact of the sub-router computed by `rfl` (`SubRouter.mutatingChecksCsrf`).
  ```lean
  ∀ (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      Lanes.Http.Endpoint.stripPrefix Rookery.Web.Routes.apiPrefix req.path = none →
        (req.sameOrigin s.origin = false ∨
            ∃ raw key,
              (Rookery.Web.browserAuth s).extract req = some raw ∧
                raw.source = Lanes.Auth.Source.cookie key ∧
                  ∀ (tok : String),
                    (Rookery.Web.browserAuth s).csrf.supplied? req = some tok →
                      Lanes.Auth.checkForm s.keys key tok = false) →
          Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Rookery.Web.router s) req) = true
  ```
- `Rookery.valid_ofApp`: **`Valid` holds across `Service.ofApp` (`Rookery.valid_ofApp`).**
  ```lean
  ∀ {R D OE : Type} (settings : Rookery.Web.Settings) (initDb : Rookery.RookeryDb)
    (requests : List Lanes.Http.Request) (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Rookery.RookeryDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Rookery.writes settings.config) Empty)
          (Lanes.Check.Service.AppReply (Rookery.writes settings.config) Empty) OE)
        Rookery.valid_ofApp._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Rookery.writes settings.config) Empty))
        fun x x_1 ↦ []),
    Rookery.Valid settings.config initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Rookery.writes settings.config)
                (Rookery.Web.router settings) initDb requests observe scenario outside answers
                Lanes.Mem.none)).toSpec.Invariant
        fun s ↦ Rookery.Valid settings.config s.db
  ```
- `Rookery.Web.api_commands_as_token`: **A bot commands as its token alone (`Rookery.Web.api_commands_as_token`).** Every command an endpoint of `Web.router`'s API sub-router runs, as the router mounts it behind its scheme and past every answer a store may give a read, names the member the request's token names, never one named in its body, and carries the token's generation, which the command's transaction checks is still the member's current token (`apiTxn`). No browser endpoint is under `/api` (`router_routesDisjoint`), so these are the endpoints a request to `/api` reaches.
  ```lean
  ∀ (s : Rookery.Web.Settings) (cfg : Lanes.Http.TrustedProxyConfig) (req : Lanes.Http.Request)
    (ep : Lanes.Http.MountedEndpoint Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd),
    ep ∈ Lanes.Http.Router.endpoints (Rookery.Web.router s) →
      ep.subRouter = (Rookery.Web.apiSubRouter s).name →
        ∀
          (eff :
            Lanes.Http.RouteM.Of Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd Empty Empty
              Lanes.Mem.None
              (Lanes.Http.RouteResult Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)),
          ep.run cfg req = some eff →
            Lanes.Http.RouteM.CommandsHold
              (fun {β} c ↦
                ∃ raw,
                  (Rookery.Web.apiAuth s).extract req = some raw ∧
                    c.name = raw.user.name ∧
                      ∀ (g : Rookery.Generation), c.op.token? = some g → g = raw.user.generation)
              eff
  ```
- `Rookery.Web.profile_confidential`: **Per-route read confidentiality on `GET /u/<name>` (`Rookery.Web.profile_confidential`).** Across any two `Loopback` states serving `Web.router s` at the same `now_ms`, `rngCounter`, `nextCall`, `outside`, and `mint`, whose stores may fail or not answer a read by one rule (`Loopback.FaultsBy`) — even when `commits`, `nextId`, every account's `members` row but whether it is there (its hash, token and API counter included), `failures`, `apiKeys`, `windows`, every other account's posts, every other session, and every follow row but the viewer's of `whom` differ arbitrarily — if `lb₁.db` and `lb₂.db` agree on whether `whom` has an account (`members.contains`, the one thing of its row a profile reads), on `whom`'s posts and, for the member and session the request's cookie names (`AuthScheme.extract`), on that session's row and whether the member follows `whom`, `Loopback.send` produces the exact same `Http.Response`.
  ```lean
  ∀ (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (whom : Rookery.Name) (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.profile.method)
        Rookery.Web.profile_confidential._auto_1 →
      autoParam (req.path = Rookery.Web.Routes.profile.path.print whom)
          Rookery.Web.profile_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router s) lb₁ lb₂)
            Rookery.Web.profile_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.Web.profile_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.Web.profile_confidential._auto_9 →
                lb₁.db.members.contains whom = lb₂.db.members.contains whom →
                  ((lb₁.db.posts.filter fun x ↦ x.author == whom) =
                      lb₂.db.posts.filter fun x ↦ x.author == whom) →
                    (∀ (raw : Lanes.Http.AuthenticatedAs Rookery.Web.SessionCred),
                        (Rookery.Web.browserAuth s).extract
                              (Lanes.Http.Loopback.arriving lb₁.now_ms req) =
                            some raw →
                          lb₁.db.sessions.get raw.user.user.session.val =
                              lb₂.db.sessions.get raw.user.user.session.val ∧
                            lb₁.db.follows.get (raw.user.user.name, whom) =
                              lb₂.db.follows.get (raw.user.user.name, whom)) →
                      (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.Web.router_routesDisjoint`: **No route shadowing in Rookery (`Rookery.Web.router_routesDisjoint`)**: no two endpoints across Rookery's browser and `/api` sub-routers share a name or match the same HTTP method and URL path.
  ```lean
  ∀ (s : Rookery.Web.Settings), Lanes.Http.Router.routesDisjoint (Rookery.Web.router s) = true
  ```
- `Rookery.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without a query or a transaction.
  ```lean
  ∀ (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Rookery.Web.router s) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Rookery.Web.router s) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Rookery.Web.router s) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response resp) ∧
            resp.status = 405
  ```
- `Rookery.Web.home_shows`: **A member's home page shows their timeline, live**: run in `Loopback` on any database, the home page of a request a session let in, when `watchTimelineQuery` answers that session's timeline `posts`, is `HomePage` of exactly those posts, in a region that watches the request's own route, with the link to older posts `olderCursor` makes of them.
  ```lean
  ∀ (db : Rookery.RookeryDb)
    (r : Rookery.Web.BrowserIn Unit (Option Rookery.TimelineCursor) Lanes.Http.Access.optional)
    (me : Lanes.Http.AuthenticatedAs Rookery.Web.BrowserUser),
    r.me = some me →
      have lb :=
        Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db
          (Lanes.Mem.held Lanes.Rpc.Fake.unanswered) Lanes.Mem.Kept.none;
      ∀ (posts : List Rookery.Post),
        Lanes.Db.DbM.runQuery
              (Rookery.watchTimelineQuery r.env.config r.now_s me.user.name me.user.session r.params)
              lb.moment db =
            Except.ok (Rookery.Under.open posts) →
          Except.map (fun x ↦ x.body)
              (lb.runProgram (Lanes.Http.HandlerM.run (Rookery.Web.home r))).snd =
            Except.ok
              (Rookery.Web.page
                  (Rookery.Web.HomePage (Rookery.Web.viewer r.csrf me) posts
                    (some (lb.mint r.request.target (Lanes.Db.Version.ofCount lb.commits) [])) r.flash
                    (Option.map (fun x ↦ Rookery.Web.Routes.home.linkWithParams () (some x))
                      (Rookery.Web.olderCursor r.env.config posts)))).body
  ```
- `Rookery.signUp_commits`: **A sign-up for a free name commits.** With the name unused and room for another account, it stores the member row it was given, with no token and no API change yet, and nothing else.
  ```lean
  ∀ (config : Rookery.Config) (n : Rookery.Name) (hash : Rookery.PasswordHash) (kind : Rookery.Kind)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    db.members.get n = none →
      db.members.size < config.maxAccounts →
        Lanes.Db.DbM.wpTotal (Rookery.signUpTxn config n hash kind)
          (fun reply db' ↦
            reply = Rookery.SignUpReply.signedUp ∧
              db'.members.get n =
                  some { name := n, hash := hash, kind := kind, token := none, lastSeq := ⟨0, ⋯⟩ } ∧
                (∀ (k : Rookery.Name), k ≠ n → db'.members.get k = db.members.get k) ∧
                  { members := db.members, posts := db'.posts, follows := db'.follows,
                      windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                      sessions := db'.sessions } =
                    db)
          m db
  ```
- `Rookery.logIn_commits`: **A right password from a visitor not locked out logs in.** On any database whose sessions are stored under their own ids (`SessionsKeyed`, part of `Valid`), for a member whose stored hash is the one checked, from a visitor not locked out at `at_s`, the log-in commits `.loggedIn` of a session `sid` at `at_s` (with the account's kind) for every drawn id no stored session holds (`DbM.wpTotalFresh`), with the member's hash replaced by `rehash` if there is one and only `n`'s member row, the visitor's failure row and the sessions written. Of the sessions: none appears but the new one, and no other account's is closed. While `n` holds fewer than `maxSessions`, the new session is stored and every other is as it was. At the limit the log-in also closes sessions of `n`'s, oldest by start and then id, and which is **not pinned down**: nothing here says the new session is not among them, as it is when `maxSessions = 0` or when `n`'s other sessions all began later (a clock set back) or in the same second under greater ids.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (visitor : Rookery.Visitor)
    (rehash : Option Rookery.PasswordHash) (m : Lanes.Moment) {db : Rookery.RookeryDb}
    {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        Rookery.FailedLogIns.locked config at_s (db.failures.get visitor.key) = false →
          (db.failures.get visitor.key).isSome = true ∨ db.failures.size < config.maxVisitors →
            Rookery.SessionsKeyed db →
              Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.sessions.get id = none)
                (Rookery.logInTxn config at_s n visitor (Rookery.Checked.right mem.hash rehash))
                (fun res db' ↦
                  ∃ sid,
                    res =
                        Rookery.LogInResult.loggedIn
                          { session := sid, at_s := at_s, kind := mem.kind } ∧
                      db.sessions.get sid.val = none ∧
                        (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                            (r : Rookery.RookeryDb.sessionsCodec.RowType),
                            db'.sessions.get k = some r →
                              db.sessions.get k = some r ∨
                                k = sid.val ∧
                                  r =
                                    { id := sid.val, user := n.val, started_s := at_s,
                                      used_s := at_s }) ∧
                          (∀ (k : Rookery.RookeryDb.sessionsCodec.KeyType)
                              (r : Rookery.RookeryDb.sessionsCodec.RowType),
                              db.sessions.get k = some r →
                                r.user ≠ n.val → db'.sessions.get k = some r) ∧
                            ((db.sessions.countWhere fun s ↦ s.user == n.val) < config.maxSessions →
                                db'.sessions.get sid.val =
                                    some
                                      { id := sid.val, user := n.val, started_s := at_s,
                                        used_s := at_s } ∧
                                  ∀ (k : Int64),
                                    k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                              db'.members.get n =
                                  some
                                    { name := mem.name, hash := rehash.getD mem.hash,
                                      kind := mem.kind, token := mem.token, lastSeq := mem.lastSeq } ∧
                                (∀ (k : Rookery.Name), k ≠ n → db'.members.get k = db.members.get k) ∧
                                  { members := db.members, posts := db'.posts, follows := db'.follows,
                                      windows := db'.windows, apiKeys := db'.apiKeys,
                                      failures := db'.failures, sessions := db.sessions } =
                                    db)
                m db
  ```
- `Rookery.logOut_commits`: **Logging out of an open session commits and closes it:** its row is gone, and every other session and table is as it was.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.logOutTxn config at_s n sid)
        (fun reply db' ↦
          reply = Rookery.Under.open () ∧
            db'.sessions.get sid.val = none ∧
              (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                { members := db'.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db.sessions } =
                  db)
        m db
  ```
- `Rookery.newToken_commits`: **A new API token for a bot with an open session commits:** the token returned is the next generation, the stored one plus one or `1` when it has none, the bot's row holds it, and only that row and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Rookery.SessionOpen config at_s n sid db →
      db.members.get n = some mem →
        mem.name = n →
          mem.kind = Rookery.Kind.bot →
            have next := (Option.map Rookery.Generation.next mem.token).getD Rookery.Generation.first;
            Lanes.Db.DbM.wpTotal (Rookery.newTokenTxn config at_s n sid)
              (fun reply db' ↦
                reply = Rookery.Under.open (Rookery.TokenReply.made next) ∧
                  db'.members.get n =
                      some
                        { name := mem.name, hash := mem.hash, kind := mem.kind, token := some next,
                          lastSeq := mem.lastSeq } ∧
                    (∀ (k : Rookery.Name), k ≠ n → db'.members.get k = db.members.get k) ∧
                      (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                        { members := db.members, posts := db'.posts, follows := db'.follows,
                            windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                            sessions := db.sessions } =
                          db)
              m db
  ```
- `Rookery.newToken_person`: **A person's account takes no API token:** under an open session, the request is answered `.notBot`, and nothing but the session's time of last use changes.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (m : Lanes.Moment) {db : Rookery.RookeryDb} {mem : Rookery.Member},
    Rookery.SessionOpen config at_s n sid db →
      db.members.get n = some mem →
        mem.kind = Rookery.Kind.person →
          Lanes.Db.DbM.wpTotal (Rookery.newTokenTxn config at_s n sid)
            (fun reply db' ↦
              reply = Rookery.Under.open Rookery.TokenReply.notBot ∧
                { members := db'.members, posts := db'.posts, follows := db'.follows,
                    windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                    sessions := db.sessions } =
                  db)
            m db
  ```
- `Rookery.webAct_post_commits`: **A signed-in member's post under the rate limit is stored under their account.** On any database where `n` has an open session and a window that takes one more post (`Window.step` counts it in `w`), the action commits `.posted id` for every drawn id none of `n`'s posts holds (`DbM.wpTotalFresh`), with the post under `(n, id)` and the window `w`; only those two rows and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (body : Rookery.Body) (m : Lanes.Moment) {db : Rookery.RookeryDb} {w : Rookery.Window},
    Rookery.SessionOpen config at_s n sid db →
      (db.members.get n).isSome = true →
        Rookery.Window.step config n at_s (db.windows.get n) = some w →
          Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.posts.get (n, id) = none)
            (Rookery.webActTxn config at_s n sid (Rookery.Action.post body))
            (fun reply db' ↦
              ∃ id,
                reply = Rookery.Under.open (Rookery.ActReply.posted id) ∧
                  db.posts.get (n, id) = none ∧
                    db'.posts.get (n, id) =
                        some { author := n, id := id, body := body, posted_s := at_s } ∧
                      (∀ (k : Rookery.Name × Int64), k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
                        db'.windows.get n = some w ∧
                          (∀ (k : Rookery.Name), k ≠ n → db'.windows.get k = db.windows.get k) ∧
                            (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                              { members := db'.members, posts := db.posts, follows := db'.follows,
                                  windows := db.windows, apiKeys := db'.apiKeys,
                                  failures := db'.failures, sessions := db.sessions } =
                                db)
            m db
  ```
- `Rookery.webAct_follow_commits`: **A signed-in member's follow is stored:** following another member, not yet followed and under the follow limit, commits `.followed` with the edge `(n, whom)`; only it and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (whom : Rookery.Name) (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      whom ≠ n →
        (db.members.get n).isSome = true →
          (db.members.get whom).isSome = true →
            db.follows.get (n, whom) = none →
              db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval < Rookery.maxFollowed →
                Lanes.Db.DbM.wpTotal
                  (Rookery.webActTxn config at_s n sid (Rookery.Action.follow whom))
                  (fun reply db' ↦
                    reply = Rookery.Under.open Rookery.ActReply.followed ∧
                      db'.follows.get (n, whom) = some { follower := n, followee := whom } ∧
                        (∀ (k : Rookery.Name × Rookery.Name),
                            k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
                          (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                            { members := db'.members, posts := db'.posts, follows := db.follows,
                                windows := db'.windows, apiKeys := db'.apiKeys,
                                failures := db'.failures, sessions := db.sessions } =
                              db)
                  m db
  ```
- `Rookery.webAct_delete_commits`: **A signed-in member's delete removes their post:** it commits `.deleted`, and only that post and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (postId : Rookery.PostId) (m : Lanes.Moment) {db : Rookery.RookeryDb} {p : Rookery.Post},
    Rookery.SessionOpen config at_s n sid db →
      db.posts.get (n, postId.val) = some p →
        Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.delete postId))
          (fun reply db' ↦
            reply = Rookery.Under.open Rookery.ActReply.deleted ∧
              db'.posts.get (n, postId.val) = none ∧
                (∀ (k : Rookery.Name × Int64),
                    k ≠ (n, postId.val) → db'.posts.get k = db.posts.get k) ∧
                  (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                    { members := db'.members, posts := db.posts, follows := db'.follows,
                        windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                        sessions := db.sessions } =
                      db)
          m db
  ```
- `Rookery.webAct_unfollow_commits`: **A signed-in member's unfollow removes the edge:** it commits `.unfollowed`, and only the edge `(n, whom)` and the session's time of last use change.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (whom : Rookery.Name) (m : Lanes.Moment) {db : Rookery.RookeryDb},
    Rookery.SessionOpen config at_s n sid db →
      Lanes.Db.DbM.wpTotal (Rookery.webActTxn config at_s n sid (Rookery.Action.unfollow whom))
        (fun reply db' ↦
          reply = Rookery.Under.open Rookery.ActReply.unfollowed ∧
            db'.follows.get (n, whom) = none ∧
              (∀ (k : Rookery.Name × Rookery.Name),
                  k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
                (∀ (k : Int64), k ≠ sid.val → db'.sessions.get k = db.sessions.get k) ∧
                  { members := db'.members, posts := db'.posts, follows := db.follows,
                      windows := db'.windows, apiKeys := db'.apiKeys, failures := db'.failures,
                      sessions := db.sessions } =
                    db)
        m db
  ```
- `Rookery.api_post_commits`: **A bot's post under the rate limit is stored and recorded.** On any database where `token` is `n`'s current token, `seq` is new and `n`'s window takes one more post (`Window.step` counts it in `w`), the call commits `.posted id` for every drawn id none of `n`'s posts holds (`DbM.wpTotalFresh`), with the post under `(n, id)`, the window `w`, `lastSeq` at `seq` and the reply recorded under `keyOf n seq`.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (token : Rookery.Generation)
    (seq : Rookery.Seq) (body : Rookery.Body) (m : Lanes.Moment) {db : Rookery.RookeryDb}
    {mem : Rookery.Member} {w : Rookery.Window},
    db.members.get n = some mem →
      mem.name = n →
        mem.token = some token →
          mem.lastSeq.val < seq.val →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              Rookery.Window.step config n at_s (db.windows.get n) = some w →
                Lanes.Db.DbM.wpTotalFresh (fun id d ↦ d.posts.get (n, id) = none)
                  (Rookery.apiTxn config at_s n token seq (Rookery.Action.post body))
                  (fun reply db' ↦
                    ∃ id,
                      reply = Rookery.ApiReply.replied (Rookery.ActReply.posted id) ∧
                        db.posts.get (n, id) = none ∧
                          db'.posts.get (n, id) =
                              some { author := n, id := id, body := body, posted_s := at_s } ∧
                            (∀ (k : Rookery.Name × Int64),
                                k ≠ (n, id) → db'.posts.get k = db.posts.get k) ∧
                              db'.windows.get n = some w ∧
                                (∀ (k : Rookery.Name), k ≠ n → db'.windows.get k = db.windows.get k) ∧
                                  db'.members.get n =
                                      some
                                        { name := mem.name, hash := mem.hash, kind := mem.kind,
                                          token := mem.token, lastSeq := seq } ∧
                                    (∀ (k : Rookery.Name),
                                        k ≠ n → db'.members.get k = db.members.get k) ∧
                                      db'.apiKeys.get (Rookery.keyOf n seq) =
                                          some
                                            { key := Rookery.keyOf n seq,
                                              requestHash := (Rookery.Action.post body).text,
                                              answer :=
                                                Rookery.RookeryDb.apiKeysKeys.payload.encode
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
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (token : Rookery.Generation)
    (seq : Rookery.Seq) (whom : Rookery.Name) (m : Lanes.Moment) {db : Rookery.RookeryDb}
    {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        mem.token = some token →
          mem.lastSeq.val < seq.val →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              whom ≠ n →
                (db.members.get whom).isSome = true →
                  db.follows.get (n, whom) = none →
                    db.follows.countWhere (Rookery.follows.col.follower.eq n ⋯).eval <
                        Rookery.maxFollowed →
                      Lanes.Db.DbM.wpTotal
                        (Rookery.apiTxn config at_s n token seq (Rookery.Action.follow whom))
                        (fun reply db' ↦
                          reply = Rookery.ApiReply.replied Rookery.ActReply.followed ∧
                            db'.follows.get (n, whom) = some { follower := n, followee := whom } ∧
                              (∀ (k : Rookery.Name × Rookery.Name),
                                  k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
                                db'.members.get n =
                                    some
                                      { name := mem.name, hash := mem.hash, kind := mem.kind,
                                        token := mem.token, lastSeq := seq } ∧
                                  (∀ (k : Rookery.Name),
                                      k ≠ n → db'.members.get k = db.members.get k) ∧
                                    db'.apiKeys.get (Rookery.keyOf n seq) =
                                        some
                                          { key := Rookery.keyOf n seq,
                                            requestHash := (Rookery.Action.follow whom).text,
                                            answer :=
                                              Rookery.RookeryDb.apiKeysKeys.payload.encode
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
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (token : Rookery.Generation)
    (seq : Rookery.Seq) (postId : Rookery.PostId) (m : Lanes.Moment) {db : Rookery.RookeryDb}
    {mem : Rookery.Member} {p : Rookery.Post},
    db.members.get n = some mem →
      mem.name = n →
        mem.token = some token →
          mem.lastSeq.val < seq.val →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              db.posts.get (n, postId.val) = some p →
                Lanes.Db.DbM.wpTotal
                  (Rookery.apiTxn config at_s n token seq (Rookery.Action.delete postId))
                  (fun reply db' ↦
                    reply = Rookery.ApiReply.replied Rookery.ActReply.deleted ∧
                      db'.posts.get (n, postId.val) = none ∧
                        (∀ (k : Rookery.Name × Int64),
                            k ≠ (n, postId.val) → db'.posts.get k = db.posts.get k) ∧
                          db'.members.get n =
                              some
                                { name := mem.name, hash := mem.hash, kind := mem.kind,
                                  token := mem.token, lastSeq := seq } ∧
                            (∀ (k : Rookery.Name), k ≠ n → db'.members.get k = db.members.get k) ∧
                              db'.apiKeys.get (Rookery.keyOf n seq) =
                                  some
                                    { key := Rookery.keyOf n seq,
                                      requestHash := (Rookery.Action.delete postId).text,
                                      answer :=
                                        Rookery.RookeryDb.apiKeysKeys.payload.encode
                                          Rookery.ActReply.deleted,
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
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (token : Rookery.Generation)
    (seq : Rookery.Seq) (whom : Rookery.Name) (m : Lanes.Moment) {db : Rookery.RookeryDb}
    {mem : Rookery.Member},
    db.members.get n = some mem →
      mem.name = n →
        mem.token = some token →
          mem.lastSeq.val < seq.val →
            db.apiKeys.get (Rookery.keyOf n seq) = none →
              Lanes.Db.DbM.wpTotal
                (Rookery.apiTxn config at_s n token seq (Rookery.Action.unfollow whom))
                (fun reply db' ↦
                  reply = Rookery.ApiReply.replied Rookery.ActReply.unfollowed ∧
                    db'.follows.get (n, whom) = none ∧
                      (∀ (k : Rookery.Name × Rookery.Name),
                          k ≠ (n, whom) → db'.follows.get k = db.follows.get k) ∧
                        db'.members.get n =
                            some
                              { name := mem.name, hash := mem.hash, kind := mem.kind,
                                token := mem.token, lastSeq := seq } ∧
                          (∀ (k : Rookery.Name), k ≠ n → db'.members.get k = db.members.get k) ∧
                            db'.apiKeys.get (Rookery.keyOf n seq) =
                                some
                                  { key := Rookery.keyOf n seq,
                                    requestHash := (Rookery.Action.unfollow whom).text,
                                    answer :=
                                      Rookery.RookeryDb.apiKeysKeys.payload.encode
                                        Rookery.ActReply.unfollowed,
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
- `Rookery.Web.timeline_confidential`: **What a member's timeline reads (`Rookery.Web.timeline_confidential`).** The query the home page asks, live, of a member's session (`watchTimelineQuery`) answers alike on any two databases that agree on that session's row and, when that session is open for the member at `at_s`, on the member's timeline (`SameTimeline`): their follow rows, and the posts of whom they follow and their own. When the session is not open for the member at `at_s`, the query's result depends only on that session's row, regardless of any follow or post rows. Whatever else differs — `members`, `windows`, `failures`, `apiKeys`, every other session, every other account's follow rows and the posts of accounts the member does not follow — it answers the same.
  ```lean
  ∀ (config : Rookery.Config) (at_s : Int64) (n : Rookery.Name) (sid : Rookery.SessionId)
    (cursor? : Option Rookery.TimelineCursor) (m : Lanes.Moment) {db₁ db₂ : Rookery.RookeryDb},
    db₁.sessions.get sid.val = db₂.sessions.get sid.val →
      ((Lanes.Auth.Rows.Sessions.holder config.sessions Rookery.RookeryDb.sessionsRef sid.val
                  at_s).runQuery
              m db₁ =
            Except.ok (some n.val) →
          Rookery.Web.SameTimeline n db₁ db₂) →
        Lanes.Db.DbM.runQuery (Rookery.watchTimelineQuery config at_s n sid cursor?) m db₁ =
          Lanes.Db.DbM.runQuery (Rookery.watchTimelineQuery config at_s n sid cursor?) m db₂
  ```
- `Rookery.Web.home_confidential`: **Read confidentiality on `GET /` (`Rookery.Web.home_confidential`).** Across any two `Loopback` states serving `Web.router s` alike (`Loopback.Alike`) with the same commit count (`lb₁.commits = lb₂.commits`, so the rendered live token's version matches), whose stores may fail or not answer a read by one rule (`Loopback.FaultsBy`) — whatever else differs (`members`, `windows`, `failures`, `apiKeys`, every other session, every other account's follow rows, and the posts of accounts the member does not follow) — `Loopback.send` produces the exact same `Http.Response` if, for the member and session the request's cookie names (`AuthScheme.extract`), the databases agree on that session's row and on their timeline (`SameTimeline`).
  ```lean
  ∀ (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.home.method) Rookery.Web.home_confidential._auto_1 →
      autoParam (req.path = Rookery.Web.Routes.home.path.print ())
          Rookery.Web.home_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router s) lb₁ lb₂)
            Rookery.Web.home_confidential._auto_5 →
          lb₁.commits = lb₂.commits →
            ∀
              (rule :
                optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                  fun {β} ↦ Lanes.Http.Loopback.neverFaults),
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                  Rookery.Web.home_confidential._auto_7 →
                autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                    Rookery.Web.home_confidential._auto_9 →
                  (∀ (raw : Lanes.Http.AuthenticatedAs Rookery.Web.SessionCred),
                      (Rookery.Web.browserAuth s).extract
                            (Lanes.Http.Loopback.arriving lb₁.now_ms req) =
                          some raw →
                        lb₁.db.sessions.get raw.user.user.session.val =
                            lb₂.db.sessions.get raw.user.user.session.val ∧
                          Rookery.Web.SameTimeline raw.user.user.name lb₁.db lb₂.db) →
                    (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.Web.api_timeline_confidential`: **Read confidentiality on `GET /api/timeline` (`Rookery.Web.api_timeline_confidential`).** Across any two `Loopback` states serving `Web.router s` alike (`Loopback.Alike`), whose stores may fail or not answer a read by one rule (`Loopback.FaultsBy`), whatever else differs, `Loopback.send` answers alike if, for the member the request's token names (`AuthScheme.extract`), the databases agree on that member's row, which holds their current token, and on their timeline (`SameTimeline`).
  ```lean
  ∀ (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.timeline.method)
        Rookery.Web.api_timeline_confidential._auto_1 →
      autoParam
          (req.path = ((Rookery.Web.apiSubRouter s).under Rookery.Web.Routes.timeline).path.print ())
          Rookery.Web.api_timeline_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router s) lb₁ lb₂)
            Rookery.Web.api_timeline_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.Web.api_timeline_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.Web.api_timeline_confidential._auto_9 →
                (∀ (raw : Lanes.Http.AuthenticatedAs Rookery.Web.BotClaim),
                    (Rookery.Web.apiAuth s).extract (Lanes.Http.Loopback.arriving lb₁.now_ms req) =
                        some raw →
                      lb₁.db.members.get raw.user.name = lb₂.db.members.get raw.user.name ∧
                        Rookery.Web.SameTimeline raw.user.name lb₁.db lb₂.db) →
                  (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.Web.api_profile_confidential`: **Read confidentiality on `GET /api/u/<name>` (`Rookery.Web.api_profile_confidential`).** As `profile_confidential`, for the JSON API: if the two databases agree on whether `whom` has an account and on `whom`'s posts, `Loopback.send` answers alike, whatever else differs, every `members` row included.
  ```lean
  ∀ (s : Rookery.Web.Settings)
    (lb₁ lb₂ : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd)
    (whom : Rookery.Name) (req : Lanes.Http.Request),
    autoParam (req.method = Rookery.Web.Routes.profile.method)
        Rookery.Web.api_profile_confidential._auto_1 →
      autoParam
          (req.path = ((Rookery.Web.apiSubRouter s).under Rookery.Web.Routes.profile).path.print whom)
          Rookery.Web.api_profile_confidential._auto_3 →
        autoParam (Lanes.Http.Loopback.Alike (Rookery.Web.router s) lb₁ lb₂)
            Rookery.Web.api_profile_confidential._auto_5 →
          ∀
            (rule :
              optParam (Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError)
                fun {β} ↦ Lanes.Http.Loopback.neverFaults),
            autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₁)
                Rookery.Web.api_profile_confidential._auto_7 →
              autoParam (Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb₂)
                  Rookery.Web.api_profile_confidential._auto_9 →
                lb₁.db.members.contains whom = lb₂.db.members.contains whom →
                  ((lb₁.db.posts.filter fun x ↦ x.author == whom) =
                      lb₂.db.posts.filter fun x ↦ x.author == whom) →
                    (lb₁.send req).snd = (lb₂.send req).snd
  ```
- `Rookery.Web.browser_session_open`: **A session logged out lets no one in (`Rookery.Web.browser_session_open`).** Whoever the browser's scheme lets in on any route, by a store that may fail or not answer a read (`Loopback.FaultsBy`), is the member and the session the request's cookie names, read at the time the request arrived, and that session's row is stored, the member's, and live at that time: a session logged out, closed at the limit, or expired lets no cookie in, on the routes that need a log-in and on those that only show more to one (`GET /u/<name>`, `GET /login`).
  ```lean
  ∀ (s : Rookery.Web.Settings)
    {lb : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd}
    {rule : Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError},
    Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb →
      ∀ (req : Lanes.Http.Request) {me : Lanes.Http.AuthenticatedAs Rookery.Web.BrowserUser},
        (Rookery.Web.browserAuth s).admittedBy (fun {β} q ↦ lb.runQuery lb.moment lb.db q) req =
            some me →
          ∃ raw,
            (Rookery.Web.browserAuth s).extract req = some raw ∧
              me.user = raw.user.user ∧
                raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
                  ∃ r,
                    lb.db.sessions.get me.user.session.val = some r ∧
                      r.user = me.user.name.val ∧
                        Lanes.Auth.Rows.Sessions.SessionRow.live s.config.sessions r
                            (max raw.user.at_s r.used_s) =
                          true
  ```
- `Rookery.Web.api_admits_token_member`: **A replaced token lets no one in (`Rookery.Web.api_admits_token_member`).** Whoever the API's scheme lets in on any route, by a store that may fail or not answer a read (`Loopback.FaultsBy`), is the member and generation the request's token names, and that generation is the member's current token: a token made before the newest lets no bot in.
  ```lean
  ∀ (s : Rookery.Web.Settings)
    {lb : Lanes.Http.Loopback Rookery.RookeryDb Rookery.RookeryError Rookery.Cmd}
    {rule : Lanes.Http.Loopback.FaultRule Rookery.RookeryDb Rookery.RookeryError},
    Lanes.Http.Loopback.FaultsBy (fun {β} ↦ rule) lb →
      ∀ (req : Lanes.Http.Request) {me : Lanes.Http.AuthenticatedAs Rookery.Web.BotUser},
        (Rookery.Web.apiAuth s).admittedBy (fun {β} q ↦ lb.runQuery lb.moment lb.db q) req = some me →
          ∃ raw,
            (Rookery.Web.apiAuth s).extract req = some raw ∧
              me.user = { name := raw.user.name, generation := raw.user.generation } ∧
                ∃ mem,
                  lb.db.members.get raw.user.name = some mem ∧ mem.token = some raw.user.generation
  ```
- `Rookery.Web.browser_commands_as_session_member`: **A browser commands as its cookie's session alone (`Rookery.Web.browser_commands_as_session_member`).** For any request outside `/api`, `/signup`, and `/login` — covering all browser cookie-session form mutations (`POST /post`, `POST /delete`, `POST /follow`, `POST /unfollow`, `POST /logout`, `POST /token`) as well as all read and static routes — every command `(Web.router s).decide req` can reach, past every answer a store may give a read, names the member extracted from the request's session cookie (`browserAuth.extract`, never one named in the form body) and carries that cookie's session id (`Op.session?`).
  ```lean
  ∀ (s : Rookery.Web.Settings) (req : Lanes.Http.Request),
    Lanes.Http.Endpoint.stripPrefix Rookery.Web.Routes.apiPrefix req.path = none →
      req.path ≠ Rookery.Web.Routes.signUp.path.print () →
        req.path ≠ Rookery.Web.Routes.logIn.path.print () →
          Lanes.Http.RouteM.CommandsHold
            (fun {β} c ↦
              ∃ raw,
                (Rookery.Web.browserAuth s).extract req = some raw ∧
                  c.name = raw.user.user.name ∧ c.op.session? = some raw.user.user.session)
            (Lanes.Http.Router.decide (Rookery.Web.router s) req)
  ```

## 5. The propositions those statements name
- `Rookery.Valid`: What holds of every database rookery's commands reach: the bounds, the `posts` and `follows` foreign keys, and `members` and `sessions` keyed by their rows.
  ```lean
  fun config db ↦
    Rookery.Bounded config db ∧
      Rookery.PostsForeignKey db ∧
        Rookery.FollowsForeignKey db ∧ Rookery.MembersKeyed db ∧ Rookery.SessionsKeyed db
  ```
- `Rookery.Op.visitor?`: The failed log-in row a command may change: its visitor's, for a log-in, and none for any other command. Each command is named, with no default, so one added later is classified when it is written.
  ```lean
  fun {β} x ↦
    match β, x with
    | .(Rookery.LogInResult), Rookery.Op.logIn at_s v checked => some v.key
    | .(Rookery.SignUpReply), Rookery.Op.signUp hash kind => none
    | .(Rookery.Under Unit), Rookery.Op.logOut at_s session => none
    | .(Rookery.Under Rookery.TokenReply), Rookery.Op.newToken at_s session => none
    | .(Rookery.Under Rookery.ActReply), Rookery.Op.web at_s session action => none
    | .(Rookery.ApiReply), Rookery.Op.api at_s token seq action => none
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Rookery.Op.token?`: The token generation a command carries: an API change's, which its transaction checks is still the member's current token; none for a command from a browser. Each command is named, with no default, so one added later is classified when it is written.
  ```lean
  fun {β} x ↦
    match β, x with
    | .(Rookery.ApiReply), Rookery.Op.api at_s token seq action => some token
    | .(Rookery.SignUpReply), Rookery.Op.signUp hash kind => none
    | .(Rookery.LogInResult), Rookery.Op.logIn at_s visitor checked => none
    | .(Rookery.Under Unit), Rookery.Op.logOut at_s session => none
    | .(Rookery.Under Rookery.TokenReply), Rookery.Op.newToken at_s session => none
    | .(Rookery.Under Rookery.ActReply), Rookery.Op.web at_s session action => none
  ```
- `Rookery.SessionsKeyed`: Every session is stored under its own id.
  ```lean
  fun db ↦ Lanes.Db.TableMap.EveryEntry (fun k s ↦ s.id = k) db.sessions
  ```
- `Rookery.SessionOpen`: Session `sid` is `n`'s and open at `at_s`: stored under its own id, neither idle nor too old.
  ```lean
  fun config at_s n sid db ↦
    ∃ r,
      db.sessions.get sid.val = some r ∧
        r.id = sid.val ∧
          r.user = n.val ∧
            Lanes.Auth.Rows.Sessions.SessionRow.live config.sessions r (max at_s r.used_s) = true
  ```
- `Rookery.Op.session?`: The session a command carries: a browser session command's (`logOut`, `newToken`, `web`), which its transaction checks is still open for the member (`Auth.Rows.Sessions.holder`); none for entry (`signUp`, `logIn`) or API (`api`) commands. Each command is named, with no default, so one added later is classified when it is written.
  ```lean
  fun {β} x ↦
    match β, x with
    | .(Rookery.Under Unit), Rookery.Op.logOut at_s session => some session
    | .(Rookery.Under Rookery.TokenReply), Rookery.Op.newToken at_s session => some session
    | .(Rookery.Under Rookery.ActReply), Rookery.Op.web at_s session action => some session
    | .(Rookery.SignUpReply), Rookery.Op.signUp hash kind => none
    | .(Rookery.LogInResult), Rookery.Op.logIn at_s visitor checked => none
    | .(Rookery.ApiReply), Rookery.Op.api at_s token seq action => none
  ```
- `Rookery.Bounded`: The rate-limit and failed-log-in bounds.
  ```lean
  fun config db ↦
    Rookery.WindowsWithin config db ∧
      Rookery.FailuresBounded config db ∧ Rookery.FailuresCapped config db
  ```
- `Rookery.PostsForeignKey`: Every post's author has an account.
  ```lean
  fun db ↦ Lanes.Db.TableMap.Every (fun p ↦ (db.members.get p.author).isSome = true) db.posts
  ```
- `Rookery.FollowsForeignKey`: Both accounts of every follow exist.
  ```lean
  fun db ↦
    Lanes.Db.TableMap.Every
      (fun f ↦ (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true)
      db.follows
  ```
- `Rookery.MembersKeyed`: Every account is stored under its own name.
  ```lean
  fun db ↦ Lanes.Db.TableMap.EveryEntry (fun k m ↦ m.name = k) db.members
  ```
- `Rookery.WindowsWithin`: No rate-limit window holds more than `maxPerWindow` posts.
  ```lean
  fun config db ↦
    Lanes.Db.TableMap.Every (fun w ↦ w.count.toInt ≤ config.maxPerWindow.toInt) db.windows
  ```
- `Rookery.FailuresBounded`: No visitor holds more than `maxFailures` failed log-ins in its window.
  ```lean
  fun config db ↦
    Lanes.Db.TableMap.Every (fun r ↦ r.count.toInt ≤ config.maxFailures.toInt) db.failures
  ```
- `Rookery.FailuresCapped`: The failures table holds at most `maxVisitors` visitors.
  ```lean
  fun config db ↦ db.failures.size ≤ config.maxVisitors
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
- Shared application configuration and public GET snapshots
- The HTTP wire format
- The template macro
- SQL compilation
