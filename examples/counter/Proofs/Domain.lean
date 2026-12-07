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
    .sometimes "the count reaches the limit" fun s => value s == config.limit,
    .sometimes "an increment at the limit is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

variable {config : Config}

theorem ofNat_within (name : String) {n : Nat} (h : n ≤ config.limit) :
    Count.Within config { name, value := Int64.ofNat n } := by
  have := config.limit_lt
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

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
    simp only [CounterDb.countsRef, CounterDb_codec_0, counts.codec, counts.key.keyOf_eq,
      beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
    subst hget
    exact ofNat_within counterName (by omega)
  · simp only [CounterDb.countsRef, CounterDb_codec_0, counts.codec, counts.key.keyOf_eq,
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
    (hlt : ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt.toNat
      < config.limit) :
    (incrementTxn config).commits m db := by
  unfold incrementTxn readCount
  db_wp
  simpa [CounterDb.countsRef_getMap] using hlt

theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toInt.toNat
      < config.limit) :
    (incrementTxn config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get counterName).getD { name := counterName, value := 0 }).value
        config.limit) := by
  unfold incrementTxn readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, DbM.liftQuery, TableRef.get,
    TableRef.getOp, DbM.run, CounterDb.countsRef_getMap]
  have hge' :
      ¬ ((db.counts.get counterName).getD { name := counterName, value := 0 }).value.toNatClampNeg
        < config.limit := hge
  simp [hge', DbM.run]

open Lanes.Http Lanes.Http.Effect in
/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem Web.router_enforces_csrf (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((Web.router origin).decide req).isPure = true := by
  refine EffectRouter.forall_routes _ req (·.isPure = true) (fun _ => rfl)
    (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  have hdirect : ep.run (Web.router origin).proxy req = some eff := by
    rcases hrun with hd | ⟨hhead, _⟩
    · simpa [Web.router, EffectRouter.normalizeReq, EffectRouter.mount, EffectRouter.empty,
        TrailingSlashPolicy.normalize] using hd
    · simp [hhead, Method.isMutating] at hmut
  have hmatch : ep.matchesReq req = true := by
    rw [← ep.run_some_iff (Web.router origin).proxy, hdirect]; rfl
  simp only [Web.router, EffectRouter.mount, EffectRouter.empty, Web.subRouter, SubRouter.mount,
    List.nil_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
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

end Counter
