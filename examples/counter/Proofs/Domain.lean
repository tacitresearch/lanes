import Lanes.Proofs
import Counter.Model

/-! The theorems of `Counter`: no request through `Web.router` takes a count past the limit. -/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

variable {config : Config}

/-- Every command keeps every count within the limit. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Within config) := by
  intro _ cmd m db hinv
  cases cmd
  unfold cmdHandler increment readCount
  db_wp
  cases hg : db.counts.get mainKey with
  | none =>
    db_wp
    intro hlt
    have h0 : (0 : Int64).toInt = 0 := rfl
    have hlt' : (0 : Int64).toInt < config.limit.toInt := by simpa [Int64.lt_iff_toInt_lt] using hlt
    have hadd := Int64.toInt_add_one_of_lt hlt
    exact TableMap.every_upsert hinv ⟨by dsimp; omega, by dsimp; omega⟩
  | some row =>
    db_wp
    intro hlt
    have hcur := hinv (mainKey, row) ((TableMap.get_some_iff_mem db.counts mainKey row).mp hg)
    dsimp at hcur
    have hlt' : row.value.toInt < config.limit.toInt := by simpa [Int64.lt_iff_toInt_lt] using hlt
    have hadd := Int64.toInt_add_one_of_lt hlt
    exact TableMap.every_upsert hinv ⟨by dsimp; omega, by dsimp; omega⟩

/-- The empty database, which the application starts from, has every count within the limit. -/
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
(`writes`), stores a `CounterDb` with every count within the limit. -/
theorem within_sql_always (config : Config) : (writes config).Always (Within config) :=
  App.Writes.always CounterDb.stores_empty first_keeps (.of_commands rfl rfl (cmd_preserves config))

/-- Below the limit, `increment` commits. -/
theorem increment_commits_below {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get mainKey).getD { name := mainKey, value := 0 }).value < config.limit) :
    (increment config).commits m db := by
  unfold increment readCount
  db_wp
  cases hg : db.counts.get mainKey <;> simpa [hg] using hlt

/-- **An increment that commits adds one.** Below the limit, `increment` commits, answers the
count of `mainKey` plus one, stores that answer under `mainKey`, and leaves every other row as it
was. -/
theorem increment_adds_one {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get mainKey).getD { name := mainKey, value := 0 }).value < config.limit) :
    (increment config).wpTotal (fun r db' =>
      r = { name := mainKey,
            value := ((db.counts.get mainKey).getD { name := mainKey, value := 0 }).value + 1 } ∧
      db'.counts.get mainKey = some r ∧
      ∀ k, k ≠ mainKey → db'.counts.get k = db.counts.get k) m db := by
  unfold increment readCount
  db_wp
  cases hg : db.counts.get mainKey <;> simp_all

/-- At the limit, `increment` aborts with `outOfBounds`, the count it read, and the limit. -/
theorem increment_aborts_at_limit {m : Moment} {ids : Nat → Int64} {i : Nat} {db : CounterDb}
    (hge : ¬ ((db.counts.get mainKey).getD { name := mainKey, value := 0 }).value < config.limit) :
    (increment config).run m ids i db =
      .error (.outOfBounds
        ((db.counts.get mainKey).getD { name := mainKey, value := 0 }).value
        config.limit) := by
  unfold increment readCount
  simp only [Bind.bind, DbM.bind, Pure.pure, TableRef.get, TableRef.getOp,
    CounterDb.countsRef_getMap]
  cases hg : db.counts.get mainKey <;> simp [hg] at hge <;>
    simp [DbM.run_bind, DbM.liftQuery, DbM.run, DbM.mapError, hg, Int64.not_lt.mpr hge]

open Lanes.Http in
open scoped Lanes.Html in
/-- **The page shows what is stored, in a region live on the page itself**: run in `Loopback` on
any database, the page's handler for any request ends in a response, not a store fault, and its
body is the page with the view of the count `readCount` reads from it, in the region `Web.countId`
that watches the request's own route. -/
theorem Web.home_shows (db : CounterDb) (request : Request) :
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router CounterDb CounterError Db.NoCmd)
      (fun c => nomatch c) db
    ∃ c, readCount.runQuery lb.moment db = .ok c ∧
      (lb.runProgram (HandlerM.run (Web.home request))).2.map (·.body) =
        .ok (Web.Page <Live of={lb.mint request.target (.ofCount lb.commits) []} id={Web.countId}>
          {Web.CounterView c.value}</Live>).document.toUTF8 := by
  intro lb
  cases hc : readCount.runQuery lb.moment db with
  | error e => exact nomatch e
  | ok c =>
    refine ⟨c, rfl, ?_⟩
    simp only [lb, Web.home, HandlerM.run_liveTotal, Loopback.runProgram_watch,
      Loopback.answer, Loopback.ofSchema, DbM.runQuery_mapError] at hc ⊢
    simp [hc, Except.mapError, Loopback.evalOffload, Response.html, Response.ofText, Except.map]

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
  -- No route is named: each endpoint a mutating method reaches checks CSRF, a fact of the
  -- sub-router computed by `rfl` (`SubRouter.mutatingChecksCsrf`), so a route added changes no proof.
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_singleton] at hsub
  subst hsub
  rw [Router.normalizeReq_strict (Web.router origin) req] at hm ⊢
  exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
    (by simp [Web.subRouter, AuthScheme.checkCsrf, AuthScheme.extract, defaultCheckCsrf, hbad]))

open Lanes.Http in
/-- **A wrong HTTP method on `/increment` is answered `405 Method Not Allowed`** without running
any query or transaction. -/
theorem Web.router_405_on_wrong_method (origin : String) (req : Request)
    (hpath : req.path = ["increment"]) (hne : req.method ≠ .post) :
    ∃ resp, (Web.router origin).decide req = .done (.response resp) ∧ resp.status = 405 := by
  -- No route is named but `/increment`: the methods it allows are computed from the router.
  have hallowed : (Web.router origin).allowedMethods req.path = [.post] := by rw [hpath]; rfl
  refine ⟨_, Router.methodNotAllowed_405 _ req (by simpa [hallowed] using hne)
    (by simp [hallowed]) (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [Web.router, Cors.applyOpt]

end Counter
