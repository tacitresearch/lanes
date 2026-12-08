import Lanes.Proofs
import Counter.Web

/-! The counter as a service, its model check, and its theorems: no request through `Web.router` takes a count past the limit. -/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- The router's queries and commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes CounterQuery Cmd Http.Effect.NoExt CounterDb CounterError Unit Unit where
  query q := q
  cmd c := (cmdHandler config).run c
  ext op := nomatch op

/-- The counter as `Check.Service.model` runs it: each request is a task of what `Web.router`
decides, answered with the response's status. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) :
    Service.App Http.Request CounterDb CounterError Unit Unit Nat Unit Empty where
  task := (routes config).decide (Web.router origin) (·.status)
  db := CounterDb.empty
  todo := requests
  outside := Service.silent Unit Unit
  faults

abbrev State := Service.State Http.Request CounterDb Unit Nat Unit

def value (s : State) : Int := ((s.db.counts.get counterName).map (·.value.toInt)).getD 0

def properties (config : Config) : List (Check.Property State) :=
  [ .always "every count is within the limit" fun s => decide (Within config s.db),
    .sometimes "the count reaches the limit" fun s => value s == config.limit.toInt,
    .sometimes "an increment at the limit is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

variable {config : Config}

/-- Every command keeps every count within the limit. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Within config) := by
  intro _ cmd m db hinv
  cases cmd
  unfold cmdHandler incrementTxn readCount
  db_wp
  intro hlt k c hget
  simp only [CounterDb.countsRef_setMap, CounterDb.countsRef_getMap] at hlt hget
  rw [TableMap.get_upsert] at hget
  by_cases hkeq : k = counterName
  · subst hkeq
    simp only [CounterDb.countsRef_codec, CounterDb.countsCodec, counts.keyOf_eq,
      beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
    subst hget
    have hcur : 0 ≤ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt := by
      cases hg : db.counts.get counterName with
      | none => simp
      | some row => exact (hinv counterName row hg).1
    have hlt' : ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt < config.limit.toInt := by
      simpa [Int64.lt_iff_toInt_lt] using hlt
    have hadd := Int64.toInt_add_one_of_lt hlt
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  · simp only [CounterDb.countsRef_codec, CounterDb.countsCodec, counts.keyOf_eq,
      beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv k c hget

theorem first_keeps : Within config CounterDb.empty := fun k c h => by
  simp [CounterDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h

/-- **The count never passes the limit.** In every state `Check.Service.model` reaches of any
requests through `Web.router`: under every interleaving of their steps, with crashes and store
calls failed or not answered that commit late or never. -/
theorem within_always (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults) :
    (Service.model (service config origin requests faults)).toSpec.Invariant fun s =>
      Within config s.db :=
  Service.invariant _ first_keeps fun _ => (routes config).task_keeps _ (cmd_preserves config) _

/-- Every raw database the store reaches, running `cmdHandler`'s commands as SQL, stores a
`CounterDb` with every count within the limit. -/
theorem within_sql_always (config : Config) :
    (DbM.Store.sqlSpec (cmdHandler config) (Db.Db.empty CounterDb.schema)).Invariant
      (fun w => ∃ db : CounterDb, Tables.Rep db w.db ∧ Within config db) :=
  DbM.Store.invariant_sql CounterDb.rep_empty first_keeps (cmd_preserves config)

theorem increment_commits_below {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get counterName).getD { name := counterName, value := 0 }).value < config.limit) :
    (incrementTxn config).commits m db := by
  unfold incrementTxn readCount
  db_wp
  simpa [CounterDb.countsRef_getMap] using hlt

theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value < config.limit) :
    (incrementTxn config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get counterName).getD { name := counterName, value := 0 }).value
        config.limit) := by
  unfold incrementTxn readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    DbM.liftQuery, TableRef.get, TableRef.getOp, DbM.run, CounterDb.countsRef_getMap]
  simp [hge, DbM.run]

open Lanes.Http Lanes.Http.Effect in
/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem Web.router_enforces_csrf (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((Web.router origin).decide req).isPure = true := by
  refine Router.forall_routes _ req (·.isPure = true) (fun _ => rfl)
    (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  have hdirect : ep.run (Web.router origin).proxy req = some eff := by
    rcases hrun with hd | ⟨hhead, _⟩
    · simpa [Web.router, Router.of, Router.normalizeReq, TrailingSlashPolicy.normalize] using hd
    · simp [hhead, Method.isMutating] at hmut
  have hmatch : ep.matchesReq req = true := by
    rw [← ep.run_some_iff (Web.router origin).proxy, hdirect]; rfl
  simp only [Web.router, Router.of, Web.subRouter, SubRouter.mount,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  rcases hmem with rfl | rfl | rfl
  · simp [Endpoint.eff, Endpoint.stripPrefix, TypedRoute.match?, Web.Routes.home, TypedRoute.get,
      hne] at hmatch
  · simp [Endpoint.eff, Endpoint.stripPrefix, TypedRoute.match?, Web.Routes.count, TypedRoute.get,
      hne] at hmatch
  · have hreq := MountedEndpoint.run_enforces_csrf _ (Web.router origin).proxy req hmatch rfl hmut
      (by simp [AuthScheme.authenticate, defaultCheckCsrf, hbad])
      (fun limit hlim => by simp [Endpoint.eff] at hlim) (fun h => by simp [Endpoint.eff] at h)
    rw [hdirect] at hreq
    cases hreq
    rfl

open Lanes.Http Lanes.Http.Effect in
/-- **A wrong HTTP method on `/increment` is answered `405 Method Not Allowed`** without running
any query or transaction. -/
theorem Web.router_405_on_wrong_method (origin : String) (req : Request)
    (hpath : req.path = ["increment"]) (hne : req.method ≠ .post) :
    ∃ resp, (Web.router origin).decide req = .pure (.response resp) ∧ resp.status = 405 := by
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
