# What is proved of `counter`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- `Counter.spec` (`Counter/Domain.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- `Counter.increment`: commits by `Counter.increment_commits_below`, `Counter.increment_adds_one`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Counter.Web.router` (`Counter/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/count` (`count`): no login required
  - POST `/increment` (`increment`): no login required
  - GET `/style.css`, `/_lanes/htmx.js` (`assets`): no login required
  - Auth scheme in `Counter.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Counter.within_always`: **The count never passes the limit.** In every state `Check.Service.model` reaches of any …
  ```lean
  ∀ (config : Counter.Config) (origin : String) (requests : List Lanes.Http.Request)
    (faults : Lanes.Check.Service.Faults),
    (Lanes.Check.Service.model (Counter.service config origin requests faults)).toSpec.Invariant
      fun s ↦ Counter.Within config s.db
  ```
- `Counter.within_sql_always`: Every raw database the store reaches, running as SQL any transaction the application writes …
  ```lean
  ∀ (config : Counter.Config),
    (Lanes.Db.DbM.Semantics.sqlSpec (Counter.spec config).alphabet
          (Lanes.Db.Sql.State.empty Counter.CounterDb.schema)).Invariant
      fun w ↦
      Exists fun db ↦ And (Counter.instDbStateCounterDb.Stores w.db db) (Counter.Within config db)
  ```
- `Counter.cmd_preserves`: Every command keeps every count within the limit.
  ```lean
  ∀ (config : Counter.Config),
    Lanes.Db.DbM.CmdPreserves (fun {R} ↦ (Counter.cmdHandler config).run) (Counter.Within config)
  ```
- `Counter.first_keeps`
  ```lean
  ∀ {config : Counter.Config}, Counter.Within config Counter.CounterDb.empty
  ```
- `Counter.increment_commits_below`
  ```lean
  ∀ {config : Counter.Config} {m : Lanes.Moment} {db : Counter.CounterDb},
    instLTInt64.lt
        ((db.counts.get Counter.mainKey).getD { name := Counter.mainKey, value := 0 }).value
        config.limit →
      Lanes.Db.DbM.commits (Counter.increment config) m db
  ```
- `Counter.increment_adds_one`: **An increment that commits adds one.** Below the limit, `increment` commits, answers the …
  ```lean
  ∀ {config : Counter.Config} {m : Lanes.Moment} {db : Counter.CounterDb},
    instLTInt64.lt
        ((db.counts.get Counter.mainKey).getD { name := Counter.mainKey, value := 0 }).value
        config.limit →
      Lanes.Db.DbM.wpTotal (Counter.increment config)
        (fun r db' ↦
          And
            (Eq r
              { name := Counter.mainKey,
                value :=
                  instHAdd.hAdd
                    ((db.counts.get Counter.mainKey).getD
                        { name := Counter.mainKey, value := 0 }).value
                    1 })
            (And (Eq (db'.counts.get Counter.mainKey) (Option.some r))
              (∀ (k : String), Ne k Counter.mainKey → Eq (db'.counts.get k) (db.counts.get k))))
        m db
  ```
- `Counter.increment_aborts_at_limit`
  ```lean
  ∀ {config : Counter.Config} {m : Lanes.Moment} {ids : Nat → Int64} {i : Nat}
    {db : Counter.CounterDb},
    Not
        (instLTInt64.lt
          ((db.counts.get Counter.mainKey).getD { name := Counter.mainKey, value := 0 }).value
          config.limit) →
      Eq (Lanes.Db.DbM.run (Counter.increment config) m ids i db)
        (Except.error
          (Counter.CounterError.outOfBounds
            ((db.counts.get Counter.mainKey).getD { name := Counter.mainKey, value := 0 }).value
            config.limit))
  ```
- `Counter.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: …
  ```lean
  ∀ (origin : String), Eq (Lanes.Http.Router.routesDisjoint (Counter.Web.router origin)) Bool.true
  ```
- `Counter.Web.router_enforces_csrf`: **Every state-changing request needs the same origin**: whatever its path, a request of a …
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    Eq req.method.isMutating Bool.true →
      Eq (req.sameOrigin origin) Bool.false →
        Eq (Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Counter.Web.router origin) req))
          Bool.true
  ```
- `Counter.Web.router_405_on_wrong_method`: **A wrong HTTP method on `/increment` is answered `405 Method Not Allowed`** without running …
  ```lean
  ∀ (origin : String) (req : Lanes.Http.Request),
    Eq req.path (List.cons "increment" List.nil) →
      Ne req.method Lanes.Http.Method.post →
        Exists fun resp ↦
          And
            (Eq (Lanes.Http.Router.decide (Counter.Web.router origin) req)
              (Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response Empty Empty resp)))
            (Eq resp.status 405)
  ```
- `Counter.Web.count_shows`: **`GET /count` shows what is stored**: run in `Loopback` on any database, the live …
  ```lean
  ∀ (db : Counter.CounterDb),
    have lb :=
      Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of List.nil)
        (fun {β} c ↦
          Counter.Web.count_shows.match_1
            (fun c ↦ Lanes.Db.TxnM Counter.CounterDb Counter.CounterError β) c)
        db;
    Exists fun c ↦
      And (Eq (Lanes.Db.DbM.runQuery Counter.readCount lb.moment db) (Except.ok c))
        (Eq
          (Except.map (fun x ↦ x.body)
            (lb.runProgram
                (Lanes.Http.HandlerM.run
                  (Counter.Web.serveCount fun view x ↦ Lanes.Http.Response.html view.render))).snd)
          (Except.ok (Counter.Web.CounterView c.value).render.toUTF8))
  ```

## 5. The application's propositions those statements name
- `Counter.Within`: Every count in `CounterDb` is between zero and the limit.
  ```lean
  fun config db ↦
    Lanes.Db.TableMap.Every
      (fun c ↦
        And (Int.instLEInt.le 0 c.value.toInt) (Int.instLEInt.le c.value.toInt config.limit.toInt))
      db.counts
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
