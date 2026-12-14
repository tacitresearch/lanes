import Lanes.Proofs
import Potluck.Web

/-! The theorems of `potluck`'s router and page: what any request to `Web.router` is answered,
whatever its route. -/

namespace Potluck.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-- **No two routes answer one request or share a name, and the sub-router's name is its own**:
what a server checks before it starts, proved, so a route or a sub-router copied under a name
already there does not build. -/
theorem router_routesDisjoint (config : Config) (origin : String) :
    (router config origin).routesDisjoint = true := rfl

/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin origin` is answered without a query or a transaction. -/
theorem router_enforces_csrf (config : Config) (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((router config origin).decide req).isDone = true := by
  -- No route is named: each endpoint a mutating method reaches checks CSRF, a fact of the
  -- sub-router computed by `rfl` (`SubRouter.mutatingChecksCsrf`), so a route added changes no proof.
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_singleton] at hsub
  subst hsub
  rw [Router.normalizeReq_strict (router config origin) req] at hm ⊢
  exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
    (by simp [subRouter, AuthScheme.checkCsrf, AuthScheme.extract, defaultCheckCsrf, hbad]))

/-- **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a
request whose path some route serves, but by none of the request's method, is answered `405` at
once, without a query or a transaction. -/
theorem router_405_on_wrong_method (config : Config) (origin : String) (req : Request)
    (hserved : (router config origin).allowedMethods req.path ≠ [])
    (hnot : req.method ∉ (router config origin).allowedMethods req.path) :
    ∃ resp, (router config origin).decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, Router.methodNotAllowed_405 _ req hnot (by simpa using hserved)
    (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [router, Cors.applyOpt]

/-- **The page shows who is signed up, in a region live on the page itself**: run in `Loopback`
on any database, the page's handler for any request ends in a response, not a store fault, and
its body is the page with the guests `guestList` reads from it, in the region `guestsId` that
watches the request's own route, and the form to sign up. -/
theorem home_shows (config : Config) (db : PotluckDb) (request : Request) :
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router PotluckDb PotluckError Db.NoCmd)
      (fun c => nomatch c) db
    ∃ guests, (guestList config).runQuery lb.moment db = .ok guests ∧
      (lb.runProgram (HandlerM.run (home config request))).2.map (·.body) =
        .ok (Page <Live of={lb.mint request.target (.ofCount lb.commits) []} id={guestsId} tag="ul">
          {GuestsView guests}</Live> SignUpForm).document.toUTF8 := by
  intro lb
  cases hg : (guestList config).runQuery lb.moment db with
  | error e => exact nomatch e
  | ok guests =>
    refine ⟨guests, rfl, ?_⟩
    simp only [lb, home, HandlerM.run_liveTotal, Loopback.runProgram_watch,
      Loopback.answer, Loopback.ofSchema, Db.DbM.runQuery_mapError] at hg ⊢
    simp [hg, Except.mapError, Loopback.evalOffload, Response.html, Response.ofText, Except.map]

end Potluck.Web
