# What is proved of `potluck`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Potluck.writes` (`Potluck/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Potluck.signUp`: commits by `Potluck.signUp_stores`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Potluck.Web.router` (`Potluck/Web.lean`)
  - GET `/` (`home`): anonymous
  - POST `/sign-up` (`signUp`): anonymous, CSRF checked
  - GET `/style.css` (`assets`): anonymous
  - Auth scheme in `Potluck.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Potluck.seated_always`: **Never more guests than seats.** Every raw database the store reaches, running as SQL any transaction the application writes (`writes`) with retries, aborts, commits not answered and crashes, stores a `PotluckDb` with at most `config.seats` guests.
  ```lean
  ∀ (config : Potluck.Config), (Potluck.writes config).Always (Potluck.Seated config)
  ```
- `Potluck.seated_served`: **No request through the router seats more guests than there are seats.** In every state `Check.Service.model` reaches of any setup from the empty database whose every task is a request through `Web.router` (`route`) and that runs no task on a timer (`taskAt = none`): under every interleaving of their steps, with crashes and store calls failed or not answered that commit late or never.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Potluck.Config) (origin : String)
    (app : Lanes.Check.Service.Setup X Potluck.PotluckDb Potluck.PotluckError Unit Unit R D OE),
    app.db = Potluck.PotluckDb.empty →
      (∀ (x : X), ∃ observe request, app.task x = Potluck.route config origin observe request) →
        autoParam (app.taskAt = none) Potluck.seated_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Potluck.Seated config s.db
  ```
- `Potluck.cmd_preserves`: Every command keeps the guests within the seats.
  ```lean
  ∀ (config : Potluck.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Potluck.cmdHandler config).run) (Potluck.Seated config)
  ```
- `Potluck.first_keeps`: The empty database, which the application starts from, seats no one.
  ```lean
  ∀ (config : Potluck.Config), Potluck.Seated config Potluck.PotluckDb.empty
  ```
- `Potluck.signUp_stores`: **A sign-up while a seat is free stores its guest.** It commits, answers `guest`, and stores it under its name.
  ```lean
  ∀ (config : Potluck.Config) (guest : Potluck.Guest) {m : Lanes.Moment} {db : Potluck.PotluckDb},
    db.guests.size < config.seats.val →
      Lanes.Db.DbM.wpTotal (Potluck.signUp config guest)
        (fun r db' ↦ r = guest ∧ db'.guests.get guest.name = some guest) m db
  ```
- `Potluck.signUp_refused_full`: **A sign-up when every seat is taken is refused**: it aborts with `full`, and so commits nothing.
  ```lean
  ∀ (config : Potluck.Config) (guest : Potluck.Guest) {m : Lanes.Moment} {db : Potluck.PotluckDb},
    config.seats.val ≤ db.guests.size →
      Lanes.Db.DbM.wpResult (Potluck.signUp config guest) (fun x x_1 ↦ False)
        (fun x ↦ x = Potluck.PotluckError.full config.seats) m db
  ```
- `Potluck.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (config : Potluck.Config) (origin : String),
    Lanes.Http.Router.routesDisjoint (Potluck.Web.router config origin) = true
  ```
- `Potluck.Web.router_enforces_csrf`: **Every state-changing request needs the same origin**: whatever its path, a request of a mutating method that fails `sameOrigin origin` is answered without a query or a transaction.
  ```lean
  ∀ (config : Potluck.Config) (origin : String) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      req.sameOrigin origin = false →
        Lanes.Db.Workflow.Of.isDone
            (Lanes.Http.Router.decide (Potluck.Web.router config origin) req) =
          true
  ```
- `Potluck.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without a query or a transaction.
  ```lean
  ∀ (config : Potluck.Config) (origin : String) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Potluck.Web.router config origin) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Potluck.Web.router config origin) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Potluck.Web.router config origin) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response Empty Empty resp) ∧
            resp.status = 405
  ```
- `Potluck.Web.home_shows`: **The page shows who is signed up, in a region live on the page itself**: run in `Loopback` on any database, the page's handler for any request ends in a response, not a store fault, and its body is the page with the guests `guestList` reads from it, in the region `guestsId` that watches the request's own route, and the form to sign up.
  ```lean
  ∀ (config : Potluck.Config) (db : Potluck.PotluckDb) (request : Lanes.Http.Request),
    have lb := Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db;
    ∃ guests,
      Lanes.Db.DbM.runQuery (Potluck.guestList config) lb.moment db = Except.ok guests ∧
        Except.map (fun x ↦ x.body)
            (lb.runProgram (Lanes.Http.HandlerM.run (Potluck.Web.home config request))).snd =
          Except.ok
            (Potluck.Web.Page
                  (Lanes.Live
                    (lb.mint Empty Empty request.target
                      (Lanes.Db.Version.ofCount (lb.commits Empty Empty)) [])
                    Potluck.Web.guestsId "ul" []
                    [Lanes.ToHtml.toHtml (Potluck.Web.GuestsView guests)])
                  Potluck.Web.SignUpForm).document.toUTF8
  ```

## 5. The propositions those statements name
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Potluck.Seated`: Never more guests than seats.
  ```lean
  fun config db ↦ db.guests.size ≤ config.seats.val
  ```
- `Potluck.Short.Valid`: A short text: one to `Short.max` characters.
  ```lean
  fun s ↦ s ≠ "" ∧ s.length ≤ Potluck.Short.max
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
