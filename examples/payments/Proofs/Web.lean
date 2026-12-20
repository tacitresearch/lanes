import Lanes.Proofs
import Shop.Web

/-! The shop's router: no two routes answer one request, a webhook command is issued only for a
request Stripe signed, and an order's status is what is stored. -/

namespace Shop.Web

open Lanes Lanes.Db Lanes.Http

/-- **No two routes answer one request or share a name, and the sub-router's name is its own**:
what a server checks before it starts, proved, so a route or a sub-router copied under a name
already there does not build. -/
theorem router_routesDisjoint (config : Config) : (router config).routesDisjoint = true := rfl

/-- **The shop's API has no ambient credentials.** No request yields credentials
from the group and every mounted endpoint is anonymous with the API policy.
A cookie-authenticated route needs its own group with CSRF protection. -/
theorem api_anonymous (config : Config) (req : Request) :
    (subRouter config).mount ∈ (router config).subs ∧
    (subRouter config).auth.extract req = none ∧
    (subRouter config).mount.endpoints.all
      (fun e => e.auth == .anon && e.policy == RoutePolicy.api none) = true :=
  ⟨List.mem_singleton_self _, rfl, rfl⟩

/-- **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a
request whose path some route serves, but by none of the request's method, is answered `405` at
once, without a query or a transaction. -/
theorem router_405_on_wrong_method (config : Config) (req : Request)
    (hserved : (router config).allowedMethods req.path ≠ [])
    (hnot : req.method ∉ (router config).allowedMethods req.path) :
    ∃ resp, (router config).decide req = .done (.response resp) ∧ resp.status = 405 :=
  Router.default_405 (router config) req hserved hnot

/-- Whether Stripe signed `req`: it has a `Stripe-Signature`, which names a time within
`tolerance_s` of when the request arrived, and one of its `v1` signatures is the HMAC of that
time and the body with the endpoint's secret. -/
def Signed (config : Config) (req : Request) : Prop :=
  ∃ header t signatures, req.header? "stripe-signature" = some header ∧
    Stripe.signatures? header = some (t, signatures) ∧
    req.arrived_ms / 1000 ≤ t + config.tolerance_s ∧ t ≤ req.arrived_ms / 1000 + config.tolerance_s ∧
    ∃ s ∈ signatures, s.toUTF8 = (Stripe.signature config.webhookSecret t req.body).toUTF8

/-- What `Stripe.verified` accepts is signed: a time within the tolerance, and a signature that
is the HMAC of the body at that time. -/
theorem verified_signed {secret : Secret} {tolerance_s now_s : Nat} {header : String}
    {body : ByteArray} (h : Stripe.verified secret tolerance_s now_s header body = true) :
    ∃ t signatures, Stripe.signatures? header = some (t, signatures) ∧
      now_s ≤ t + tolerance_s ∧ t ≤ now_s + tolerance_s ∧
      ∃ s ∈ signatures, s.toUTF8 = (Stripe.signature secret t body).toUTF8 := by
  unfold Stripe.verified at h
  split at h
  · next t signatures hsig =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bytes.same_iff] at h
    obtain ⟨⟨hlo, hhi⟩, s, hs, heq⟩ := h
    exact ⟨t, signatures, hsig, hlo, hhi, s, hs, heq.symm⟩
  · cases h

/-- The commands a request may issue: an order placed (its key guards it), and a webhook only
when Stripe signed the request. Each command is named, with no default, so a command added later
is classified when it is written. -/
def SignedHooks (config : Config) (req : Request) : {β : Type} → Cmd β → Prop
  | _, .place .. => True
  | _, .webhook _ => Signed config req

/-- A webhook request read as an event was signed. -/
theorem webhookEvent_signed {config : Config} {req : Request} {w : Webhook}
    (h : webhookEvent config req = .event w) : Signed config req := by
  unfold webhookEvent at h
  split at h
  · cases h
  · next header hheader =>
    by_cases hv : Stripe.verified config.webhookSecret config.tolerance_s (req.arrived_ms / 1000)
      header req.body = true
    · exact ⟨header, verified_signed hv |>.choose, _, hheader, (verified_signed hv).choose_spec.choose_spec⟩
    · simp [hv] at h

/-- **A webhook is acted on only when Stripe signed it.** Whatever the request, every webhook
command the router issues for it is of a request whose `Stripe-Signature` verifies with the
endpoint's secret, signed within `tolerance_s` of when it arrived: a request not so signed is
answered without changing an order. -/
theorem router_webhook_signed (config : Config) (req : Request) :
    RouteM.CommandsHold (SignedHooks config req) ((router config).decide req) := by
  refine Router.commands_allowed _ req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict (router config) req] at hrun
  -- A `HEAD` is tried as a `GET`: the same headers, body and time.
  obtain ⟨r, hr, hrun⟩ : ∃ r : Request, (Signed config r → Signed config req) ∧
      ep.run (router config).proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨req, id, h⟩
    · exact ⟨{ req with method := .get }, id, h⟩
  revert hrun
  refine Router.forall_mem_of (P := fun ep => ep.run _ r = some eff → _)
    (fun sub hsub ep hep hrun => ?_) ep hmem
  simp only [List.mem_singleton] at hsub
  subst hsub
  obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
  refine SubRouter.mountEndpoint_commandsHold_ctx _ e _ hrun fun _ fn auth' _ _ _ hm => ?_
  simp only [subRouter, List.mem_cons, List.not_mem_nil, or_false] at he
  -- Each endpoint: a read issues nothing, and each branch of a write issues a command its own
  -- request carries, a webhook only when its event was signed.
  repeat' rcases he with rfl | he
  all_goals first
    | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
    | refine Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ _ _ fun _ _ _ _ => ?_
      try dsimp only
      repeat' split
      all_goals first
        | exact HandlerM.commandsHold_pure _
        | (rename_i w hw
           exact HandlerM.commandsHold_bind
             (HandlerM.commandsHold_cmd (hr (webhookEvent_signed hw)))
             fun _ => HandlerM.commandsHold_pure _)
        -- A command `SignedHooks` asks no signature of.
        | exact HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd trivial)
            fun _ => HandlerM.commandsHold_pure _

/-- **An order's status is what is stored**: the router serves `GET /orders/<order>` by the
endpoint whose handler is `orderStatus` of the route's capture, and that handler, run in
`Loopback` on any database, ends in a response, not a store fault, and answers the status of the
order stored under its id (`StatusBody`), or `404` when there is none. -/
theorem orderStatus_shows (config : Config) (db : ShopDb) (order : OrderId) :
    (subRouter config).mountEndpoint orderStatusEndpoint ∈ (router config).endpoints ∧
    orderStatusEndpoint = (.read "orderStatus" Routes.orderStatus .anon fun r => orderStatus r.captures) ∧
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router ShopDb ShopError Db.NoCmd)
      (fun c => nomatch c) db
    (lb.runProgram (HandlerM.run (orderStatus order))).2 =
      .ok (match db.orders.get order with
        | some o => (Said.read o.status).response
        | none => (Said.refused 404 "no such order").response) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold router
    refine SubRouter.mountEndpoint_mem_of _ (List.mem_singleton_self _) ?_
    simp [subRouter]
  intro lb
  have hq : ∀ m, (statusQuery order).runQuery m db = .ok ((db.orders.get order).map (·.status)) :=
    fun m => by simp [statusQuery, Db.DbM.runQuery_bind, Db.DbM.pure_eq]
  simp only [lb, orderStatus, HandlerM.run_bind, HandlerM.run_total, Workflow.Of.query_bind,
    Loopback.runProgram_query, Loopback.ofSchema_runQuery, Loopback.ofSchema_db]
  cases h : db.orders.get order <;> simp [hq, h, Except.mapError, Said.order]

end Shop.Web
