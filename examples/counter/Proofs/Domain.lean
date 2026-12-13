import Lanes.Proofs
import Counter.Web

/-! `Counter` as a service, its model check, and its theorems: no request through `Web.router` takes a count past the limit. -/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- The router's commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes CounterDb CounterError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- `Counter` as `Check.Service.model` runs it: each request is a task of what `Web.router`
decides, answered with the response's status. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) : Service.Closed Http.Request CounterDb CounterError Nat where
  task := (routes config).decide (Web.router origin) (·.status)
  db := CounterDb.empty
  todo := requests
  faults

abbrev State := Service.State Http.Request CounterDb Unit Nat Unit

def value (s : State) : Int := ((s.db.counts.get "main").map (·.value.toInt)).getD 0

def properties (config : Config) : List (Check.Property State) :=
  [ (within config).always (·.db),
    .sometimes "the count reaches the limit" fun s => value s == config.limit.toInt,
    .sometimes "an increment at the limit is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

variable {config : Config}

/-- Every command keeps every count within the limit. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Within config) := by
  intro _ cmd m db hinv
  cases cmd
  unfold cmdHandler increment readCount
  db_wp [CounterDb.countsRef_getMap]
  cases hg : db.counts.get "main" with
  | none =>
    db_wp [CounterDb.countsRef_setMap]
    intro hlt
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hlt' : (0 : Int64).toInt < config.limit.toInt := by simpa [Int64.lt_iff_toInt_lt] using hlt
    have hadd := Int64.toInt_add_one_of_lt hlt
    exact TableMap.every_upsert hinv ⟨by dsimp; omega, by dsimp; omega⟩
  | some row =>
    db_wp [CounterDb.countsRef_setMap]
    intro hlt
    have hcur := hinv ("main", row) ((TableMap.get_some_iff_mem db.counts "main" row).mp hg)
    dsimp at hcur
    have hlt' : row.value.toInt < config.limit.toInt := by simpa [Int64.lt_iff_toInt_lt] using hlt
    have hadd := Int64.toInt_add_one_of_lt hlt
    exact TableMap.every_upsert hinv ⟨by dsimp; omega, by dsimp; omega⟩

theorem first_keeps : Within config CounterDb.empty := TableMap.every_empty _

/-- **The count never passes the limit.** In every state `Check.Service.model` reaches of any
requests through `Web.router`: under every interleaving of their steps, with crashes and store
calls failed or not answered that commit late or never. -/
theorem within_always (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults) :
    (Service.model (service config origin requests faults)).toSpec.Invariant fun s =>
      Within config s.db :=
  Service.invariant _ first_keeps fun _ => (routes config).task_preserves _ (cmd_preserves config) _

/-- Every raw database the store reaches, running as SQL any transaction the application writes
with (`spec`), stores a `CounterDb` with every count within the limit. -/
theorem within_sql_always (config : Config) :
    (DbM.Semantics.sqlSpec (spec config).alphabet (Db.Sql.State.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, DbState.Stores w.db db ∧ Within config db) :=
  App.Spec.invariant_sql CounterDb.stores_empty first_keeps
    (.of_commands rfl rfl (cmd_preserves config))

theorem increment_commits_below {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get "main").getD { name := "main", value := 0 }).value < config.limit) :
    (increment config).commits m db := by
  unfold increment readCount
  db_wp [CounterDb.countsRef_getMap]
  cases hg : db.counts.get "main" <;> simpa [hg] using hlt

/-- **An increment that commits adds one.** Below the limit, `increment` commits, answers the
count of `"main"` plus one, stores that answer under `"main"`, and leaves every other row as it
was. -/
theorem increment_adds_one {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get "main").getD { name := "main", value := 0 }).value < config.limit) :
    (increment config).wpTotal (fun r db' =>
      r = { name := "main",
            value := ((db.counts.get "main").getD { name := "main", value := 0 }).value + 1 } ∧
      db'.counts.get "main" = some r ∧
      ∀ k, k ≠ "main" → db'.counts.get k = db.counts.get k) m db := by
  unfold increment readCount
  db_wp [CounterDb.countsRef_getMap, CounterDb.countsRef_setMap]
  cases hg : db.counts.get "main" <;> simp_all

theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get "main").getD { name := "main", value := 0 }).value < config.limit) :
    (increment config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get "main").getD { name := "main", value := 0 }).value
        config.limit) := by
  unfold increment readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    TableRef.get, TableRef.getOp, CounterDb.countsRef_getMap]
  cases hg : db.counts.get "main" <;> simp [hg] at hge <;>
    simp [DbM.run_bind, DbM.liftQuery, DbM.run, hg, Int64.not_lt.mpr hge]

open Lanes.Http in
/-- **`GET /count` shows what is stored**: run in `Loopback` on any database, the live
fragment's body is the view of what `readCount` reads from it. -/
theorem Web.count_shows (db : CounterDb) :
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router CounterDb CounterError Db.NoCmd)
      (fun c => nomatch c) db
    (lb.runProgram (Web.serveCount fun view status _ => .html view.render status)).2.body =
      (Web.renderResult (readCount.runQuery lb.moment db)).1.render.toUTF8 := by
  intro lb
  simp only [lb, Web.serveCount, RouteM.withLiveQuery, Loopback.runProgram_watch,
    Loopback.answer, Loopback.ofSchema]
  cases readCount.runQuery _ db <;> simp [Loopback.evalOffload, Response.html, Response.ofText]

open Lanes.Http in
/-- **No two routes answer one request or share a name, and the sub-router's name is its own**:
what a server checks before it starts, proved, so a route or a sub-router copied under a name
already there does not build. -/
theorem Web.router_routesDisjoint (origin : String) : (Web.router origin).routesDisjoint = true := rfl

open Lanes.Http in
/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem Web.router_enforces_csrf (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((Web.router origin).decide req).isDone = true := by
  refine Router.forall_mutating_routes _ req hmut fun ep hmem hmatch => ?_
  rw [Router.normalizeReq_strict (Web.router origin) req] at hmatch ⊢
  simp only [Web.router, Router.mem_of, exists_eq_left, SubRouter.mem_mount, Web.subRouter,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  obtain ⟨e, he, rfl⟩ := hmem
  rcases he with rfl | rfl | rfl | rfl
  · simp [Endpoint.readAnon, Endpoint.read, Endpoint.stripPrefix, Route.match?, Web.Routes.home, Route.get, hne] at hmatch
  · simp [Endpoint.readAnon, Endpoint.read, Endpoint.stripPrefix, Route.match?, Web.Routes.count, Route.get, hne] at hmatch
  · exact .inr ⟨rfl, by simp [AuthScheme.extract, defaultCheckCsrf, hbad]⟩
  · simp [Endpoint.static, Endpoint.stripPrefix, Static.serve_non_get _ _ hne] at hmatch

open Lanes.Http in
/-- **A wrong HTTP method on `/increment` is answered `405 Method Not Allowed`** without running
any query or transaction. -/
theorem Web.router_405_on_wrong_method (origin : String) (req : Request)
    (hpath : req.path = ["increment"]) (hne : req.method ≠ .post) :
    ∃ resp, (Web.router origin).decide req = .done (.response resp) ∧ resp.status = 405 := by
  rcases req with ⟨method, path, query, headers, body, arrived_ms, peerAddr, parsedMultipart⟩
  simp only at hpath hne
  subst hpath
  let req : Request := { method, path := ["increment"], query, headers, body, arrived_ms, peerAddr, parsedMultipart }
  have h1 : Web.Routes.home.path.parseExact ["increment"] = none := rfl
  have h2 : Web.Routes.count.path.parseExact ["increment"] = none := rfl
  have hm1 : Web.Routes.home.method = .get := rfl
  have hm2 : Web.Routes.count.method = .get := rfl
  have hm3 : Web.Routes.increment.method = .post := rfl
  have hcss : Web.stylesheet.path = ["style.css"] := rfl
  have hnone : (Web.router origin).findEndpoint req = none := by
    cases method
    all_goals first
      | exact absurd rfl hne
      | simp [req, Http.Router.findEndpoint,
          Http.Router.normalizeReq, TrailingSlashPolicy.normalize,
          Web.router, Web.subRouter, SubRouter.mount,
          Endpoint.readAnon, Endpoint.writeAnon, Endpoint.read, Endpoint.write,
          Endpoint.static, Static.serve, hcss,
          Endpoint.stripPrefix, Route.match?, h1, h2, hm1, hm2, hm3]
  have hallowed : ((Web.router origin).allowedMethods req.path).isEmpty = false := rfl
  have hdec := Http.Router.methodNotAllowed_405 (Web.router origin) req hnone hallowed
    (by simp [Web.router])
    (by simp [Web.router, TrailingSlashPolicy.redirectTarget?])
    (by simp [Http.Router.subPreflight?, Web.router, Web.subRouter, SubRouter.mount])
  refine ⟨_, hdec, ?_⟩
  simp only [Cors.applyOpt, Web.router, Http.Router.of_cors, Http.Router.of_onMethodNotAllowed]
  unfold defaultMethodNotAllowed Http.formatError
  split <;> rfl

end Counter
