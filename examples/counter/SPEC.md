# What is proved of `counter`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Counter.writes` (`Counter/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Counter.increment`: commits by `Counter.increment_adds_one`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Counter.Web.router` (`Counter/Web.lean`)
  - GET `/` (`home`): anonymous, cache headers left to handler
  - POST `/increment` (`increment`): anonymous, CSRF checked, cache headers left to handler
  - GET `/style.css`, `/_lanes/htmx.js` (`assets`): anonymous, cache headers left to handler
  - Auth scheme in `Counter.Web.subRouter`: none (no request is logged in)
  - Process memory: none

## 4. Gated theorems (statements, without proofs)
- `Counter.within_always`: **The count never passes the limit.** Every raw database the store reaches, running as SQL any transaction the application writes (`writes`) with retries, aborts, commits not answered and crashes, stores a `CounterDb` with every count within the limit.
  ```lean
  ∀ (config : Counter.Config), (Counter.writes config).Always (Counter.Within config.limit)
  ```
- `Counter.within_served`: **No request through the router takes the count past the limit.** In every state `Check.Service.model` reaches of any setup from the empty database whose every task is a request through `Web.router` (`route`) and that runs no task on a timer (`taskAt = none`): under every interleaving of their steps, with crashes and store calls failed or not answered that commit late or never.
  ```lean
  ∀ {X R D OE : Type} [inst : BEq X] (config : Counter.Config) (origin : String)
    (app : Lanes.Check.Service.Setup X Counter.CounterDb Counter.CounterError Unit Unit R D OE),
    app.db = Counter.CounterDb.empty →
      (∀ (x : X), ∃ observe request, app.task x = Counter.route config origin observe request) →
        autoParam (app.taskAt = none) Counter.within_served._auto_1 →
          (Lanes.Check.Service.model app).toSpec.Invariant fun s ↦ Counter.Within config.limit s.db
  ```
- `Counter.cmd_preserves`: Every command keeps every count within the limit.
  ```lean
  ∀ (config : Counter.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Counter.cmdHandler config).run)
      (Counter.Within config.limit)
  ```
- `Counter.first_keeps`: The empty database, which the application starts from, has every count within the limit.
  ```lean
  ∀ (limit : Counter.Limit), Counter.Within limit Counter.CounterDb.empty
  ```
- `Counter.increment_adds_one`: **An increment below the limit adds one.** It commits, answers the count of `mainKey` plus one, stores that answer under `mainKey`, and leaves every other row as it was.
  ```lean
  ∀ (limit : Counter.Limit) {m : Lanes.Moment} {db : Counter.CounterDb},
    (Option.map (fun x ↦ x.value) (db.counts.get Counter.mainKey)).getD 0 < limit.val →
      Lanes.Db.DbM.wpTotal (Counter.increment limit)
        (fun r db' ↦
          r =
              { name := Counter.mainKey,
                value := (Option.map (fun x ↦ x.value) (db.counts.get Counter.mainKey)).getD 0 + 1 } ∧
            db'.counts.get Counter.mainKey = some r ∧
              ∀ (k : String), k ≠ Counter.mainKey → db'.counts.get k = db.counts.get k)
        m db
  ```
- `Counter.increment_refused_at_limit`: **An increment at the limit is refused**: it aborts with `atLimit`, the count it read and the limit, and so commits nothing.
  ```lean
  ∀ (limit : Counter.Limit) {m : Lanes.Moment} {db : Counter.CounterDb},
    limit.val ≤ (Option.map (fun x ↦ x.value) (db.counts.get Counter.mainKey)).getD 0 →
      Lanes.Db.DbM.wpResult (Counter.increment limit) (fun x x_1 ↦ False)
        (fun x ↦
          x =
            Counter.CounterError.atLimit
              ((Option.map (fun x ↦ x.value) (db.counts.get Counter.mainKey)).getD 0) limit)
        m db
  ```
- `Counter.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (origin : String), Lanes.Http.Router.routesDisjoint (Counter.Web.router origin) = true
  ```
- `Counter.Web.router_enforces_csrf`: **Every state-changing request needs the same origin**: whatever its path, a request of a mutating method that fails `sameOrigin origin` is answered without a query or a transaction.
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      req.sameOrigin origin = false →
        Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Counter.Web.router origin) req) = true
  ```
- `Counter.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without a query or a transaction.
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Counter.Web.router origin) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Counter.Web.router origin) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Counter.Web.router origin) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response resp) ∧
            resp.status = 405
  ```
- `Counter.Web.home_shows`: **The page shows what is stored, in a region live on the page itself**: run in `Loopback` on any database, the page's handler for any request ends in a response, not a store fault, and its body is the page with the view of the count `readCount` reads from it, in the region `countId` that watches the request's own route.
  ```lean
  ∀ (db : Counter.CounterDb) (request : Lanes.Http.Request),
    have lb :=
      Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db
        (Lanes.Mem.held Lanes.Rpc.Fake.unanswered) Lanes.Mem.Kept.none;
    ∃ c,
      Lanes.Db.DbM.runQuery Counter.readCount lb.moment db = Except.ok c ∧
        Except.map (fun x ↦ x.body)
            (lb.runProgram (Lanes.Http.HandlerM.run (Counter.Web.home request))).snd =
          Except.ok
            (Counter.Web.Page
                  (Lanes.Live (lb.mint request.target (Lanes.Db.Version.ofCount lb.commits) [])
                    Counter.Web.countId "div" []
                    [Lanes.ToHtml.toHtml (Counter.Web.CounterView c.value)])).document.toUTF8
  ```

## 5. The propositions those statements name
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Counter.Within`: Every count in `CounterDb` is from zero to the limit.
  ```lean
  fun limit db ↦ Lanes.Db.TableMap.Every (fun c ↦ 0 ≤ c.value ∧ c.value ≤ limit.val) db.counts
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
