import Lanes.Proofs
import Counter.Web

/-! The counter as a service, its model check, and its theorems: no request through `Web.router` takes a count past the limit. -/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- The router's queries and commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes (QueryM CounterDb CounterError) Cmd Http.Effect.NoExt CounterDb CounterError Unit Unit where
  query q := q
  cmd c := (cmdHandler config).run c
  ext op := nomatch op

/-- The counter as `Check.Service.model` runs it: each request is a task of what `Web.router`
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
  unfold cmdHandler incrementTxn readCount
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
  Service.invariant _ first_keeps fun _ => (routes config).task_keeps _ (cmd_preserves config) _

/-- Every raw database the store reaches, running as SQL any transaction the application writes
with (`spec`), stores a `CounterDb` with every count within the limit. -/
theorem within_sql_always (config : Config) :
    (DbM.Store.sqlSpec (spec config).alphabet (Db.Db.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, Tables.Rep db w.db ∧ Within config db) :=
  App.Spec.invariant_sql CounterDb.rep_empty first_keeps
    (.of_commands rfl rfl (cmd_preserves config))

theorem increment_commits_below {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get "main").getD { name := "main", value := 0 }).value < config.limit) :
    (incrementTxn config).commits m db := by
  unfold incrementTxn readCount
  db_wp [CounterDb.countsRef_getMap]
  cases hg : db.counts.get "main" <;> simpa [hg] using hlt

theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get "main").getD { name := "main", value := 0 }).value < config.limit) :
    (incrementTxn config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get "main").getD { name := "main", value := 0 }).value
        config.limit) := by
  unfold incrementTxn readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    TableRef.get, TableRef.getOp, CounterDb.countsRef_getMap]
  cases hg : db.counts.get "main" <;> simp [hg] at hge <;>
    simp [DbM.run_bind, DbM.liftQuery, DbM.run, hg, Int64.not_lt.mpr hge]

open Lanes.Http Lanes.Http.Effect in
/-- **`GET /count` shows what is stored**: run in `Effect.Loopback` on any database, the live
fragment's body is the view of what `readCount` reads from it. -/
theorem Web.count_shows (config : Config) (origin : String) (db : CounterDb) :
    let lb := Loopback.ofSchema (Web.router origin) (cmdHandler config).run db
    (lb.runProgram (Web.serveCount fun view status _ => .html view.render status)).2.body =
      (Web.renderResult (readCount.runQuery lb.moment db)).1.render.toUTF8 := by
  intro lb
  simp only [lb, Web.serveCount, RouteProgram.withLiveQuery, Loopback.runProgram_watch,
    Loopback.answer, Loopback.ofSchema]
  cases readCount.runQuery _ db <;> simp [Loopback.evalOffload, Response.html, Response.ofText]

open Lanes.Http Lanes.Http.Effect in
/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem Web.router_enforces_csrf (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((Web.router origin).decide req).isDone = true := by
  refine Router.forall_mutating_routes _ req hmut fun ep hmem hmatch => ?_
  have hnorm : (Web.router origin).normalizeReq req = req := by
    simp [Web.router, Router.of, Router.normalizeReq, TrailingSlashPolicy.normalize]
  rw [hnorm] at hmatch ⊢
  simp only [Web.router, Router.of, Web.subRouter, SubRouter.mount,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  rcases hmem with rfl | rfl | rfl
  · simp [Endpoint.eff, Endpoint.stripPrefix, TypedRoute.match?, Web.Routes.home, TypedRoute.get, hne] at hmatch
  · simp [Endpoint.eff, Endpoint.stripPrefix, TypedRoute.match?, Web.Routes.count, TypedRoute.get, hne] at hmatch
  · exact .inr ⟨rfl, by simp [AuthScheme.authenticate, defaultCheckCsrf, hbad]⟩

open Lanes.Http Lanes.Http.Effect in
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
  have hnone : (Web.router origin).findEndpoint req = none := by
    cases method
    all_goals first
      | exact absurd rfl hne
      | simp [req, Http.Effect.Router.findEndpoint,
          Http.Effect.Router.normalizeReq, TrailingSlashPolicy.normalize,
          Web.router, Http.Effect.Router.of, Web.subRouter, SubRouter.mount, Endpoint.eff,
          Endpoint.stripPrefix, TypedRoute.match?, h1, h2, hm1, hm2, hm3]
  have hallowed : ((Web.router origin).allowedMethods req.path).isEmpty = false := rfl
  have hdec := Http.Effect.Router.methodNotAllowed_405 (Web.router origin) req hnone hallowed
    (by simp [Web.router, Http.Effect.Router.of])
    (by simp [Web.router, Http.Effect.Router.of, TrailingSlashPolicy.redirectTarget?])
    (by simp [Http.Effect.Router.subPreflight?, Web.router, Http.Effect.Router.of, Web.subRouter, SubRouter.mount])
  refine ⟨_, hdec, ?_⟩
  simp only [Cors.applyOpt, Web.router, Http.Effect.Router.of]
  unfold defaultMethodNotAllowed Http.formatError
  split <;> rfl

end Counter
