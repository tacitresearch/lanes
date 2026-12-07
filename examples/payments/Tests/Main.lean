import Lanes
import Lanes.Check
import Lanes.Db.DbMCheck
import Shop.Serve
import Proofs.Model
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import Tests.Fakes.Stripe
import Tests.Service

/-!
`lake test`.

1. Exhaustive exact model checks (`DbM.execModelWithOutside` over `shopProcess`, `execStore`,
   `shopStorePort`, and `shopExtOutside`): one order under restarts, crashes, reordered delivery,
   store failures/losses, all Stripe answers (`200`, `401`, `429`, `500`, `unknown`, lost), and
   webhooks (`succeeded`, `requiresPaymentMethod`, unseen payments). Every check is exact, fails
   unless every listed fault fired, and reaches every witness.
2. Generic reproducible DST with automatic trace shrinking (`DbM.dstWithOutside` + `shopEventRole`
   chaos→heal over two orders, crashes, restarts, reordering, store losses, and all Stripe answers;
   zero ad-hoc policies or tick hacks).
3. Pure front-end tests over `Http.Effect.Loopback` (no socket): orders placed under idempotency
   keys, replay, `409` on `Idempotency-Key` payload mismatch, order conflict, validation, signed /
   forged / late / future / other-shop / wrong-amount webhooks, and Stripe classification.
4. Live PostgreSQL + fake Stripe tests when `LANES_POSTGRES=host:port` is set: schema DDL
   verification against `Shop.first`, `Serve.start` with `effectBackendE` + `typedStoreE` +
   `Worker.startDbMWith`, atomic `onChargeFinished` saving `stripe_charge_id` on `orders` before
   any webhook arrives, webhook settlement, retry on `429` and lost answer under the same key,
   restart idempotence, and expired-key refusal.
-/

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs Lanes.Model Shop

def config : Shop.Config :=
  { jobs := { batch_max := 2, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

/-- The clock and the customers: the times still to tick, the orders still to place, and the
attempts the worker made, which the service may answer. -/
structure Driver where
  ticks : List Int64
  toPlace : List Action
  attempts : List (Int64 × Int64) := []
  deriving DecidableEq, Hashable

instance : BEq Driver := instBEqOfDecidableEq

def driver (ticks : List Int64) (toPlace : List Action) : Outside ShopIn ShopOut Driver where
  init := { ticks, toPlace }
  allow d
    | .tick t _ => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .action (.webhook _) => none
    | .action a => if a ∈ d.toPlace then some { d with toPlace := d.toPlace.erase a } else none
    | .ran .. | .store _ => none
  observe d
    | .inl (.run run lease _ _) =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | _ => d

abbrev Held := Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)

abbrev ExtD := Driver × Held

abbrev ShopDriver := DbM.OutsideDriver ShopDb ShopError StoreReq StoreAns ExtD

abbrev ShopOutsideWorld :=
  DbM.OutsideWorld (Worker.State × Nat) ShopIn ShopOut ShopDb ShopError StoreReq StoreAns ExtD

abbrev ShopEvent := Process.Event ShopIn ShopOut

/-- The faults of one exact check, and how much the outside may say. -/
structure Faults where
  name : String
  maxCrashes : Nat := 0
  maxRestarts : Nat := 0
  mayReorder : Bool := false
  /-- Whether the store may fail a call, and leave one unanswered. -/
  storeFails : Bool := false
  /-- What Stripe may answer beside a payment made and nothing. -/
  refusals : List Stripe.Answer := [.rejected 401 ""]
  /-- What a webhook may say of a payment the shop has seen. -/
  statuses : List Payments.Status := [.succeeded]
  /-- The kinds of event that must each fire. -/
  fires : List String
  reorders : Bool := false

def extSamples (f : Faults) (d : ShopDriver) : List ShopIn :=
  let drv := d.2.1
  let model := d.2.2.server
  let things := model.inner.inner.things
  let fresh := s!"pi_{things.length + 7}"
  drv.ticks.head?.toList.map (fun t => .tick t 0)
    ++ drv.toPlace.map ShopIn.action
    ++ drv.attempts.flatMap (fun (id, lease) =>
      ((.made fresh .processing :: f.refusals).map fun a => .ran id lease (.answer a))
        ++ [.ran id lease .unknown])
    ++ things.flatMap (fun t => f.statuses.map fun st => .action (.webhook ⟨t.id, st, t.params⟩))
    ++ model.inner.inner.unseen.map fun (_, p) => .action (.webhook ⟨fresh, .succeeded, p⟩)

def ordersOf (db : ShopDb) : List Shop.Order :=
  db.orders.entries.map (·.2)

def jobsOf (db : ShopDb) : List (Job Charge) :=
  db.charges.entries.filterMap (fun (_, r) => charges.decodeJobRow r)

def surelyPaid (worlds : List (DbM.Store.World ShopDb ShopError StoreReq StoreAns)) : Bool :=
  worlds.all fun world => (ordersOf world.db).any (·.status == Status.paid)

instance : DecidableEq Held := inferInstance
instance : DecidableEq ExtD := inferInstance
instance : DecidableEq ShopDriver := inferInstance
instance : DecidableEq ShopOutsideWorld := inferInstance

structure W where
  base : ShopOutsideWorld
  crashes : Nat := 0
  restarts : Nat := 0
  pendingReset : Bool := false
  everPaid : Bool := false
  deriving DecidableEq, Hashable

instance : BEq W := instBEqOfDecidableEq

def W.worlds (w : W) : List (DbM.Store.World ShopDb ShopError StoreReq StoreAns) := w.base.2.1.worlds
def W.service (w : W) : Held := w.base.2.2.2
def W.things (w : W) : List (Effects.Thing IntentId Payments.Status Charge) :=
  w.base.2.2.2.server.inner.inner.things

def eventKind : ShopEvent → String
  | .input _ => "input"
  | .deliver _ => "deliver"
  | .output _ => "output"
  | .crash => "crash"
  | .restart => "restart"

def shopCtxs : Db.Call StoreReq → List DbM.Store.CallCtx :=
  fun _ => [{ moment := { now_ms := 0, seed := 0 }, baseId := 1 }]

def shopModel (ticks : List Int64) (toPlace : List Action) (f : Faults) : Check.Model W ShopEvent :=
  let cfg : DbM.CheckConfig :=
    { fault := { mayCrash := f.maxCrashes > 0 || f.maxRestarts > 0, mayReorder := f.mayReorder }
      storeFails := f.storeFails
      storeUnknown := f.storeFails }
  let base := DbM.execModelWithOutside (shopProcess config) (execStore config) ShopDb.empty
    shopStorePort (shopExtOutside (driver ticks toPlace) 1) (extSamples f) cfg shopCtxs
  let mk (b : ShopOutsideWorld) (crashes restarts : Nat) (pendingReset everPaid : Bool) : W :=
    { base := b, crashes, restarts, pendingReset, everPaid := everPaid || surelyPaid b.2.1.worlds }
  { init := base.init.map fun b => mk b 0 0 false false
    next := fun w =>
      (base.next w.base).flatMap fun (ev, b') =>
        match ev with
        | .crash =>
          (if w.crashes < f.maxCrashes then
            [(ev, mk b' (w.crashes + 1) w.restarts false w.everPaid)]
          else [])
          ++ (if w.restarts < f.maxRestarts then
            [(ev, mk b' w.crashes (w.restarts + 1) true w.everPaid)]
          else [])
        | .restart =>
          let b'' :=
            if w.pendingReset then ({ b'.1 with state := ({}, b'.1.state.2) }, b'.2) else b'
          [(ev, mk b'' w.crashes w.restarts false w.everPaid)]
        | _ => [(ev, mk b' w.crashes w.restarts w.pendingReset w.everPaid)] }

def failedCall (w : W) : Bool :=
  w.base.1.inbox.any fun
    | .store ⟨_, .failed _⟩ => true
    | _ => false

-- Unreachable on an ordered inbox: a webhook about a payment is sent only after the answer that made it.
def overtaken (w : W) : Bool :=
  w.base.1.inbox.any fun
    | .ran _ _ (.answer (.made pid _)) =>
      w.things.any (fun t => t.id == pid && t.state == .succeeded)
        && w.worlds.any fun world => (ordersOf world.db).any (·.status == Status.paid)
    | _ => false

def declineAfterPaid (w : W) : Bool :=
  surelyPaid w.worlds && w.base.1.inbox.any fun
    | .action (.webhook ⟨_, .requiresPaymentMethod, _⟩) => true
    | _ => false

def chargedOnce (w : W) : Bool := chargesFor w.service 0 ≤ 1

def paidSucceeded (worlds : List (DbM.Store.World ShopDb ShopError StoreReq StoreAns))
    (things : List (Effects.Thing IntentId Payments.Status Charge)) : Bool :=
  worlds.all fun world => (ordersOf world.db).all fun o =>
    o.status != Status.paid || things.any fun t =>
      t.params.order == o.id && t.state == .succeeded

def allCharged (worlds : List (DbM.Store.World ShopDb ShopError StoreReq StoreAns)) : Bool :=
  worlds.all fun world => (ordersOf world.db).all fun o =>
    (jobsOf world.db).any fun j => j.id == o.id && j.work.order == o.id

/-- Whether, in some database the store may hold, the charge of order 0 is failed with the note
of a `401`, and `also` holds of that database. -/
def rejected (w : W) (also : ShopDb → Bool := fun _ => true) : Bool :=
  w.worlds.any fun world =>
    (jobsOf world.db).any (fun j => j.status == .failed && j.note == "401 ") && also world.db

def check (f : Faults) :=
  Check.search (shopModel [0] [.place "k" 0 5] f)
    ([ .always "no order is charged twice" chargedOnce,
      .always "every order has its charge job" (fun w => allCharged w.worlds),
      .always "an order paid has a payment that succeeded" (fun w => paidSucceeded w.worlds w.things),
      .always "an order paid in every database the store may hold stays so" fun w =>
        !w.everPaid || surelyPaid w.worlds,
      .sometimes "an order is paid" fun w => w.worlds.any fun world =>
        (ordersOf world.db).any (·.status == Status.paid),
      .sometimes "a charge is failed by a rejection" (rejected ·),
      .sometimes "a charge is failed by a rejection and its order is paid" (rejected · fun db =>
        (ordersOf db).any (·.status == Status.paid)) ]
      ++ (if f.storeFails then
        [.sometimes "a call to the store is answered failed" failedCall,
         .sometimes "a call to the store is not answered, and may still take effect" fun w =>
          w.worlds.any (!·.lost.isEmpty)]
      else [])
      ++ (if f.reorders then
        [.sometimes "a webhook overtakes the answer that made its payment, and pays the order" overtaken]
      else [])
      ++ (if f.statuses.contains .requiresPaymentMethod then
        [.sometimes "a webhook that the payment was declined comes to an order paid" declineAfterPaid]
      else []))
    {} eventKind

def everyRefusal : List Stripe.Answer := [.rejected 401 "", .rejected 429 "", .uncertain 500 ""]

def restartOnly : Faults :=
  { name := "with a restart only, and no crash or failed call"
    maxRestarts := 1
    refusals := everyRefusal, statuses := [.succeeded, .requiresPaymentMethod], fires := ["restart"] }

def crashing : Faults :=
  { name := "with a crash, a restart, and reordered delivery, and no failed call"
    maxCrashes := 1, maxRestarts := 1, mayReorder := true, refusals := everyRefusal,
    fires := ["crash", "restart"], reorders := true }

def reordering : Faults :=
  { name := "with reordered delivery and no crash, restart, or failed call"
    mayReorder := true, fires := ["deliver", "output"], reorders := true }

def storeFailing : Faults :=
  { name := "with a restart, and calls to the store failed and not answered, and no crash"
    maxRestarts := 1, storeFails := true, fires := ["restart"] }

def small : List Faults := [restartOnly, crashing, reordering, storeFailing]

def large : List Faults :=
  [ { crashing with statuses := [.succeeded, .requiresPaymentMethod] },
    { reordering with
        name := "with reordered delivery, all Stripe refusals, and decline webhooks"
        refusals := everyRefusal, statuses := [.succeeded, .requiresPaymentMethod] },
    { storeFailing with refusals := everyRefusal } ]

def checked (f : Faults) : List Lanes.Testing.Result :=
  let report := check f
  [ .check s!"payments: no order charged twice, and an order paid has a payment that succeeded, {f.name}"
      report (report.renderModel (fun _ => "") reprStr),
    .ofBool .check s!"payments, {f.name}: each of {f.fires} fired"
      (f.fires.all fun kind => (report.coverage.lookup kind).any (· > 0)) "" ]

/-! ## Generic `DbM.dstWithOutside` chaos→heal DST (zero ad-hoc policies) -/

def dstFaults : Faults :=
  { name := "two orders with crashes, restarts, reordering, store losses, and all Stripe answers"
    mayReorder := true, storeFails := true
    refusals := everyRefusal, statuses := [.succeeded, .requiresPaymentMethod], fires := [] }

def dstCheck (runs : Nat := 120) :=
  let ticks : List Int64 := [0, 100, 200, 300, 400, 500, 600, 700, 800, 900]
  let toPlace := [.place "k0" 0 5, .place "k1" 1 7]
  let cfg : DbM.CheckConfig :=
    { fault := { mayCrash := true, mayReorder := true }
      storeFails := true
      storeUnknown := true }
  let bothPaid (w : ShopOutsideWorld) : Bool :=
    w.2.1.worlds.any fun world =>
      let os := ordersOf world.db
      os.any (fun o => o.id == 0 && o.status == Status.paid)
        && os.any (fun o => o.id == 1 && o.status == Status.paid)
  DbM.dstWithOutside (shopProcess config) (execStore config) ShopDb.empty
    shopStorePort (shopExtOutside (driver ticks toPlace) 1) (extSamples dstFaults)
    [ .always "no order is charged twice" fun w =>
        chargesFor w.2.2.2 0 ≤ 1 && chargesFor w.2.2.2 1 ≤ 1,
      .always "every order has its charge job" fun w => allCharged w.2.1.worlds,
      .always "an order paid has a payment that succeeded" fun w =>
        paidSucceeded w.2.1.worlds w.2.2.2.server.inner.inner.things,
      .sometimes "both orders are paid in one run" bothPaid,
      .sometimes "a crash occurs" fun w => !w.1.up,
      .sometimes "a call to the store is not answered, and may still take effect" fun w =>
        w.2.1.worlds.any (!·.lost.isEmpty) ]
    cfg shopEventRole
    { runs, maxSteps := 200, firstSeed := 0 } shopCtxs

def dstChecked (runs : Nat := 120) : Lanes.Testing.Result :=
  let r := dstCheck runs
  .ofBool .check s!"payments (DST): {dstFaults.name}" r.ok
    (if r.ok then "" else r.renderModel (fun _ => "") reprStr)

/-! ## Over HTTP, on a database in memory (`Http.Effect.Loopback`) -/

open Lanes.Http Shop.Testing.Stripe

def settings : Web.Settings := { webhookSecret := ⟨"whsec_test"⟩ }

def payment (order amount : Int64) (status : Payments.Status) (config : Shop.Config := config) : Intent :=
  ⟨s!"pi_{order.toInt}", status, config.create ⟨order, amount, 0⟩⟩

/-- Another shop that charges the same account. -/
def otherShop : Shop.Config := { config with name := ⟨"other", by decide⟩ }

/-- Stripe's webhook about `i`, signed with `secret` at 1000, arriving at `arrived_s`. -/
def hook (i : Intent) (arrived_s : Nat := 1000) (secret : Secret := settings.webhookSecret) : Request :=
  { webhook secret 1000 ["stripe", "webhook"] ((eventBody 0 i).getD .empty) with
    arrived_ms := arrived_s * 1000 }

def said (r : Response) : Nat × String :=
  (r.status, (String.fromUTF8? r.body).getD "")

def makeLoopback :
    Http.Effect.Loopback ShopQuery ShopCmd ShopDb Http.Effect.NoExt ShopError where
  router := Web.router config settings
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db c :=
    match ((cmdHandler config).run c).run m ids 0 db with
    | .ok res => .ok res
    | .error e => .aborted e
  db := ShopDb.empty
  now_ms := 1000 * 1000

def postOrder (lb : Http.Effect.Loopback ShopQuery ShopCmd ShopDb Http.Effect.NoExt ShopError)
    (fields : List (String × String)) (headers : List (String × String) := []) :=
  lb.send {
    method := .post, path := ["orders"]
    headers := ("content-type", "application/x-www-form-urlencoded") :: headers
    body := (encodeForm fields).toUTF8 }

def getStatus (lb : Http.Effect.Loopback ShopQuery ShopCmd ShopDb Http.Effect.NoExt ShopError)
    (order : Nat) :=
  lb.send { method := .get, path := ["orders", toString order] }

def webTests : List (String × Bool) :=
  let key (k : String) := [("Idempotency-Key", k)]
  let lb := makeLoopback
  let (lb, placed) := postOrder lb [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, again) := postOrder lb [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, mismatch) := postOrder lb [("order", "1"), ("amount", "999")] (key "k1")
  let (lb, other) := postOrder lb [("order", "1"), ("amount", "500")] (key "k2")
  let (lb, keyless) := postOrder lb [("order", "3"), ("amount", "500")]
  let (lb, free) := postOrder lb [("order", "3"), ("amount", "0")] (key "k3")
  let (lb, negOrder) := postOrder lb [("order", "-1"), ("amount", "500")] (key "kneg")
  let (lb, _) := postOrder lb [("order", "2"), ("amount", "700")] (key "k4")
  let (lb, before) := getStatus lb 1
  let (lb, missing) := getStatus lb 3
  let (lb, forged) := lb.send (hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩))
  let (lb, late) := lb.send (hook (payment 1 500 .succeeded) 1301)
  let (lb, future) := lb.send (hook (payment 1 500 .succeeded) 699)
  let (lb, theirs) := lb.send (hook (payment 1 500 .succeeded otherShop))
  let (lb, _) := lb.send (hook (payment 1 501 .succeeded))
  let (lb, unpaid) := getStatus lb 1
  let (lb, noted) := lb.send (hook (payment 1 500 .succeeded) 1300)
  let (lb, paid) := getStatus lb 1
  let (lb, _) := lb.send (hook (payment 1 500 .requiresPaymentMethod))
  let (lb, stillPaid) := getStatus lb 1
  let (lb, _) := lb.send (hook (payment 2 700 .requiresPaymentMethod))
  let (lb, declined) := getStatus lb 2
  let (lb, _) := lb.send (hook (payment 2 700 .succeeded))
  let (lb, paidLater) := getStatus lb 2
  let (_, stranger) := lb.send (hook ⟨"pi_9", .succeeded, { amount := 5, currency := "usd", method := "pm_card_visa" }⟩)
  [ ("payments web: an order is placed under its key, replayed identically, and refused under another key",
      said placed == (200, "placed\n") && said again == (200, "placed\n")
        && other.status == 409),
    ("payments web: reusing an Idempotency-Key with a different payload returns 409",
      mismatch.status == 409),
    ("payments web: an order without a key, negative order id, or for nothing is refused",
      keyless.status == 400 && free.status == 400 && negOrder.status == 400 && missing.status == 404),
    ("payments web: a webhook with another secret, too late, or too far in the future pays nothing",
      forged.status == 400 && late.status == 400 && future.status == 400
        && said before == (200, "placed\n") && said unpaid == (200, "placed\n")),
    ("payments web: another shop's payment for an order of the same number, and a payment of another amount, pay nothing",
      said theirs == (200, "ignored\n") && said unpaid == (200, "placed\n")),
    ("payments web: Stripe's webhook that the payment succeeded pays the order, for good",
      said noted == (200, "noted\n") && said paid == (200, "paid\n")
        && said stillPaid == (200, "paid\n")),
    ("payments web: an order declined is paid when its payment succeeds after all",
      said declined == (200, "declined\n") && said paidLater == (200, "paid\n")),
    ("payments web: an event about a payment that is no order's is acknowledged, with nothing done",
      said stranger == (200, "ignored\n")),
    ("payments: a 401 and a 400 fail a charge at once, a 429 is tried again, and the note says what Stripe answered",
      let verdict (status : Nat) (body : String) := classify (Stripe.interpret { status, body := body.toUTF8 })
      verdict 401 "{\"error\":{\"type\":\"invalid_request_error\"}}" == .fatal "401 invalid_request_error"
        && verdict 400 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"parameter_unknown\"}}"
          == .fatal "400 parameter_unknown"
        && verdict 429 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"rate_limit\"}}"
          == .retry "429 rate_limit"),
    ("payments: a payment made is the charge done; a repeat refused and an uncertain answer are tried again",
      classify (.made "pi_1" .requiresPaymentMethod) == .ok
        && classify (.refused 400 "idempotency_error") == .retry "400 idempotency_error"
        && classify (.uncertain 500 "api_error") == .retry "500 api_error"
        && classify (.uncertain 402 "card_error") == .retry "402 card_error"),
    ("payments: of the rejections only a 429 is tried again: 400, 428, 430 and 499 fail the charge",
      [400, 428, 429, 430, 499].map (fun status => classify (.rejected status "x"))
        == [.fatal "400 x", .fatal "428 x", .retry "429 x", .fatal "430 x", .fatal "499 x"]),
    ("payments: a 429 before the last attempt leaves the charge due again, one at the last fails it, each with its note",
      let job (attempts : Int64) : Job Charge :=
        { id := 1, key := chargeKey 1, work := ⟨1, 500, 0⟩, due_ms := 0, status := .pending, attempts, lease := 1 }
      let after (attempts : Int64) (a : Stripe.Answer) := config.jobs.finishedSafe 0 (job attempts) (classify a)
      (after 1 (.rejected 429 "rate_limit")).status == .pending && (after 1 (.rejected 429 "rate_limit")).note == "429 rate_limit"
        && (after 2 (.rejected 429 "rate_limit")).status == .failed && (after 2 (.rejected 429 "rate_limit")).note == "429 rate_limit"
        && (after 1 (.rejected 401 "invalid_request_error")).status == .failed
        && (after 1 (.rejected 401 "invalid_request_error")).note == "401 invalid_request_error"),
    ("payments: a webhook about the payment the shop made for a charge names that charge, and another shop's none",
      [(1, 500), (-7, 1), (9007199254740993, 99999999)].all fun ((order, amount) : Int64 × Int64) =>
        let c := config.create ⟨order, amount, 1764400000000⟩
        config.hook? ⟨"pi_1", .succeeded, c.amount, c.metadata⟩
            == some ⟨"pi_1", .succeeded, ⟨order, amount, 1764400000000⟩⟩
          && otherShop.hook? ⟨"pi_1", .succeeded, c.amount, c.metadata⟩ == none) ]

/-! ## As it is served, on PostgreSQL and a fake Stripe -/

open Std.Async in
def deployment (stripe : Fake) : Serve.Deployment :=
  { config := { jobs := { attempts_max := 4, lease_ms := 1000, backoff_ms := 50, backoff_max_ms := 200 }
                attempt_ms := 300, method := "pm_usBankAccount_processing", name := ⟨"test", by decide⟩ }
    web := settings, stripe := stripe.account
    server := { port := 0 }, poll_ms := 50 }

open Std.Async in
structure StartedShop where
  db : Postgres.Database
  running : Serve.Running
  getOrder : Int64 → Async (Option Shop.Order)

open Std.Async in
def startShop (pg : Postgres.Client.Config) (d : Serve.Deployment) :
    Async (Except String StartedShop) := do
  let db : Postgres.Database :=
    { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
  let problems ← db.prepareSchema ShopDb.schema
  unless problems.isEmpty do
    db.close
    return .error s!"prepareSchema failed: {problems}"
  let handler := cmdHandler d.config
  let source ← Postgres.Typed.Source.new {}
  let backend := db.effectBackendE handler (cmdKind := ShopCmd.kind)
  let store := db.typedStoreE handler source
  let running ← Serve.start backend store d
  let getOrder (id : Int64) : Async (Option Shop.Order) := do
    match ← store.query (orderQuery id) with
    | .ok o => return o
    | _ => return none
  return .ok { db, running, getOrder }

open Std.Async in
def flow (pg : Postgres.Client.Config) (stripe : Fake) :
    Async (List (String × Bool)) := do
  let d := deployment stripe
  let .ok first ← startShop pg d
    | return [("payments on postgres: the shop starts", false)]
  let port := first.running.port
  let askAt (port : UInt16) (r : Request) : Async (Nat × String) := do
    let answer ← Client.exchange { host := "127.0.0.1", port, request := r } { timeout_ms := 5000 }
    return (Lanes.Testing.status answer, Lanes.Testing.text answer)
  let placeAt (port : UInt16) (key : String) (order amount : Nat) : Async (Nat × String) :=
    askAt port { method := .post, path := ["orders"]
                 headers := [("idempotency-key", key), ("content-type", "application/x-www-form-urlencoded")]
                 body := (encodeForm [("order", toString order), ("amount", toString amount)]).toUTF8 }
  let ask := askAt port
  let place := placeAt port
  let status (order : Nat) : Async (Nat × String) := ask { method := .get, path := ["orders", toString order] }
  let orderOf (i : Intent) : Option Int64 :=
    (d.config.hook? ⟨i.id, i.status, i.create.amount, i.create.metadata⟩).map (·.params.order)
  let charged (order : Int64) (amount : Int64) : Async Nat :=
    return ((← stripe.intents).filter fun i =>
      orderOf i == some order && i.create.amount == amount.toNatClampNeg).length
  let once (order : Int64) (amount : Int64) : Async Bool :=
    Lanes.Testing.waitFor 8000 (every_ms := 20) do return (← charged order amount) == 1
  let tell (id : String) (to : Payments.Status) : Async (Nat × String) := do
    let some body ← stripe.move id to | return (0, "the fake does not move the payment so")
    ask (webhook settings.webhookSecret ((← Lanes.Clock.wallMs) / 1000) ["stripe", "webhook"] body)
  let placed ← place "k1" 1 500
  let again ← place "k1" 1 500
  let mismatch ← place "k1" 1 999
  let charged1 ← once 1 500
  -- Atomic `onChargeFinished` saga hook persists `stripe_charge_id` on `orders` before any webhook arrives.
  let expectedKey := Stripe.jobKey d.config.name ⟨1, 0⟩
  let chargeRecorded ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    match ← first.getOrder 1 with
    | some o => return o.stripeChargeId == some expectedKey
    | none => return false
  let waiting ← status 1
  let told ← tell "pi_1" .succeeded
  let paid ← status 1
  stripe.refuse 1
  discard <| place "k2" 2 700
  let charged2 ← once 2 700
  stripe.silence 1
  discard <| place "k3" 3 900
  let lost ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    return ((← stripe.keys).filter (· == (← stripe.keys).getLast?.getD "")).length ≥ 2
      && (← stripe.keys).length ≥ 5
  let charged3 ← once 3 900
  let declined ← tell "pi_2" .requiresPaymentMethod
  let order2 ← status 2
  first.running.stop
  first.db.close
  let keys ← stripe.keys
  let .ok again2 ← startShop pg d
    | return [("payments on postgres: the shop starts again", false)]
  -- Time for a charge that must not happen.
  Std.Async.sleep 400
  let port2 := again2.running.port
  let after ← askAt port2 { method := .get, path := ["orders", "1"] }
  again2.running.stop
  again2.db.close
  let restarted := (← stripe.keys).length == keys.length
  let .ok old ← startShop pg { d with config := { d.config with key_ms := ⟨0, by decide⟩ } }
    | return [("payments on postgres: the shop starts a third time", false)]
  let port3 := old.running.port
  let late ← placeAt port3 "k4" 4 300
  -- Time for a charge that must not be sent.
  Std.Async.sleep 400
  old.running.stop
  old.db.close
  let intents ← stripe.intents
  return [
    ("payments on postgres: an order placed twice under its key is charged once, and payload mismatch returns 409",
      placed == (200, "placed\n") && again == (200, "placed\n") && mismatch.1 == 409 && charged1
        && intents.head?.bind orderOf == some 1),
    ("payments on postgres: atomic onChargeFinished records stripe_charge_id on orders before webhook arrives",
      chargeRecorded),
    ("payments on postgres: a charge answered is not an order paid; Stripe's webhook pays it",
      waiting == (200, "placed\n") && told == (200, "noted\n") && paid == (200, "paid\n")),
    ("payments on postgres: a charge Stripe refuses for now is made again under the same key, once",
      charged2 && (keys.filter (· == keys.getD 1 "")).length == 2),
    ("payments on postgres: a charge whose answer is lost is made again under the same key, and Stripe makes one payment",
      lost && charged3 && intents.length == 3),
    ("payments on postgres: a webhook that the payment failed declines its order",
      declined == (200, "noted\n") && order2 == (200, "declined\n")),
    ("payments on postgres: after a restart the orders are as they were and nothing is charged again",
      after == (200, "paid\n") && restarted),
    ("payments on postgres: a charge past its key's time is not sent",
      late == (200, "placed\n") && (← stripe.keys).length == keys.length) ]

/-- The schema-generated migration makes the declared tables. -/
def migrationsDeclared : Bool :=
  let made := Shop.migrations.foldl (fun tables m => m.schema tables) []
  made.length == ShopDb.schema.length && ShopDb.schema.all made.contains

/-- Schema-generated `first` SQL against `first` on PostgreSQL, from the database without tables. -/
def firstCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let some (_, sql) := Shop.postgresMigrations.head? | return ["no migration"]
  let .ok s ← (Postgres.connect pg).block | return ["connects"]
  let result ← (Postgres.Typed.runMigration s [] {} sql (Shop.first.schema [])).block
  (s.close).block
  return match result with
    | .ok (catalog, got) => catalog ++ Postgres.Migration.differs Shop.first {} got
    | .error e => [e]

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "payments on postgres" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := portText.toNat!.toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let errors ← (Postgres.Typed.reset pg ShopDb.schema (Shop.postgresMigrations.map (·.1))).block
  unless errors.isEmpty do return [(s!"payments on postgres: the tables are dropped: {errors}", false)]
  let differs ← firstCompared pg
  for d in differs.take 3 do IO.println s!"  {d}"
  let compared := ("payments: on PostgreSQL, schema-generated DDL makes what `first` gives",
    differs.isEmpty)
  Lanes.block do
    let stripe ← Fake.start (hold_ms := 400)
    return compared :: (← try flow pg stripe finally stripe.stop)

def main (args : List String) : IO UInt32 := do
  if args.contains "--large" then
    Lanes.Testing.report args (large.flatMap checked ++ [dstChecked 500]
      ++ Shop.ServiceTests.results Shop.ServiceTests.large)
  else Lanes.Testing.report args (small.flatMap checked ++ [dstChecked 120]
    ++ Shop.ServiceTests.results
    ++ [← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Lanes.Testing.Result.tests (webTests
      ++ [("payments: the migrations make the declared tables", migrationsDeclared)] ++ (← live)))
