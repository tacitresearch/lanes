import Lanes
import Lanes.Check
import Lanes.Db.Check
import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import Tests.Fakes.Stripe

/-!
`lake test`. First the model checks of the shop: its worker beside the store's
model, with the shop's transactions running at any moment, and the payment model. One order:
its charge answered with a payment being processed, a `401`, a `429`, a `500`, `unknown` or
never; webhooks that it succeeded or was declined for every payment the service may have made,
in any order, each delivered at most once, and that it succeeded for payments the shop never
heard of. No order is charged twice, an order paid has a payment that succeeded, an order paid
in every database the store may hold stays so, and an order is paid. A charge is failed by a rejection, and one so failed has its order paid: the model
reads a rejection as `unknown`, after which the payment may exist.

Each check names the faults it runs with (`Faults`), reaches every witness, and fails unless
each of its faults fired. A fault the coverage line does not count has a witness of
its own: a link that reorders, a webhook overtaking the answer that made its payment; a store
that fails calls, a call answered failed. `small` is what `lake test` runs. `large` is the same
checks at wider bounds, run by `lake exe check --large` on a schedule
(`.github/workflows/services.yml`). All are exact.

Retries are checked of the worker itself (`LanesTests/Worker.lean`); at most once is proved, with
retries and restarts (`Shop.charged_at_most_once`).

Then the shop over HTTP on a database in memory (`Http.RouterLoopback`): orders placed under keys,
and webhooks signed, forged, late, repeated, of another amount, and about the payment another
shop of the account made for an order of the same number.

Then, when `LANES_POSTGRES=host:port` names a PostgreSQL (`scripts/postgres-test-server`), the
shop as it is served, on it and on a fake Stripe (`Tests/Fakes/Stripe.lean`): each
order is charged once, under one key, when Stripe refuses the first attempt and when its answer
is lost; an order is paid by Stripe's webhook alone; after a restart nothing is charged again;
and a charge past its key's time is not sent.
-/

open Lanes Lanes.Db Lanes.Db.Jobs Shop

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
    | .inl (.tick t _) => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .inr (.inl a) => if a ∈ d.toPlace then some { d with toPlace := d.toPlace.erase a } else none
    | _ => none
  observe d
    | .inl (.run run lease _ _) =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | _ => d

abbrev Held := Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)

abbrev D := (Driver × Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)) × Held

instance : DecidableEq Held := inferInstance

instance : DecidableEq (Driver × Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)) := inferInstance

instance : BEq D := instBEqOfDecidableEq

def theWorld (ticks : List Int64) (toPlace : List Action) : Outside ShopIn ShopOut D :=
  world (driver ticks toPlace) {} config (Db.empty schema) 1 (ownIds (store config))

/-- The faults of one check, and how much the outside may say. -/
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

def samples (f : Faults) (d : D) : List ShopIn :=
  let model := d.2.server
  let things := model.inner.inner.things
  let fresh := s!"pi_{things.length + 7}"
  d.1.1.ticks.head?.toList.map (fun t => .inl (.tick t 0))
    ++ d.1.1.toPlace.map (fun a => .inr (.inl a))
    ++ Db.samples (store config) Worker.storePort f.storeFails f.storeFails d.1.2 (ownIds (store config))
    ++ d.1.1.attempts.flatMap (fun (id, lease) =>
      ((.made fresh .processing :: f.refusals).map fun a => .inl (.ran id lease (.answer a)))
        ++ [.inl (.ran id lease .unknown)])
    ++ things.flatMap (fun t => f.statuses.map fun st => .inr (.inl (.webhook ⟨t.id, st, t.params⟩)))
    ++ model.inner.inner.unseen.map fun (_, p) => .inr (.inl (.webhook ⟨fresh, .succeeded, p⟩))

def ordersOf (db : Db) : List Shop.Order := (db.rows orders.table.name).filterMap orders.ofRow

def surelyPaid (d : D) : Bool :=
  d.1.2.worlds.all fun world => (ordersOf world.db).any (·.status == Status.paid)

abbrev ShopEvent := Lanes.Model.Process.Event ShopIn ShopOut

structure W where
  proc : Lanes.Model.Process.World (Worker.State × Nat) ShopIn ShopOut
  outside : D
  crashes : Nat := 0
  restarts : Nat := 0
  pendingReset : Bool := false
  everPaid : Bool := false
  deriving DecidableEq, Hashable

instance : BEq W := instBEqOfDecidableEq

def W.worlds (w : W) : List (Db.World (Action ⊕ Req) (Reply ⊕ Ans Charge)) := w.outside.1.2.worlds
def W.service (w : W) : Held := w.outside.2
def W.things (w : W) : List (Effects.Thing IntentId Payments.Status Charge) :=
  w.outside.2.server.inner.inner.things

def eventKind : ShopEvent → String
  | .input _ => "input"
  | .deliver _ => "deliver"
  | .output _ => "output"
  | .crash => "crash"
  | .restart => "restart"

def shopModel (ticks : List Int64) (toPlace : List Action) (f : Faults) : Check.Model W ShopEvent :=
  let fcfg : Lanes.Model.Process.FaultConfig :=
    { mayCrash := f.maxCrashes > 0 || f.maxRestarts > 0, mayReorder := f.mayReorder }
  let base := (worker config).withOutsideModel (theWorld ticks toPlace) fcfg (samples f)
  let mk (p : Lanes.Model.Process.World (Worker.State × Nat) ShopIn ShopOut) (d : D)
      (crashes restarts : Nat) (pendingReset everPaid : Bool) : W :=
    { proc := p, outside := d, crashes, restarts, pendingReset, everPaid := everPaid || surelyPaid d }
  { init := base.init.map fun (p, d) => mk p d 0 0 false false
    next := fun w =>
      (base.next (w.proc, w.outside)).flatMap fun (ev, (p', d')) =>
        match ev with
        | .crash =>
          (if w.crashes < f.maxCrashes then
            [(ev, mk p' d' (w.crashes + 1) w.restarts false w.everPaid)]
          else [])
          ++ (if w.restarts < f.maxRestarts then
            [(ev, mk p' d' w.crashes (w.restarts + 1) true w.everPaid)]
          else [])
        | .restart =>
          let p'' := if w.pendingReset then { p' with state := ({}, p'.state.2) } else p'
          [(ev, mk p'' d' w.crashes w.restarts false w.everPaid)]
        | _ => [(ev, mk p' d' w.crashes w.restarts w.pendingReset w.everPaid)] }

def failedCall (w : W) : Bool :=
  w.proc.inbox.any fun
    | .inl (.store ⟨_, .failed .conflict⟩) => true
    | _ => false

-- Unreachable on an ordered inbox: a webhook about a payment is sent only after the answer that made it.
def overtaken (w : W) : Bool :=
  w.proc.inbox.any fun
    | .inl (.ran _ _ (.answer (.made pid _))) =>
      w.things.any (fun t => t.id == pid && t.state == .succeeded)
        && w.worlds.any fun world => (ordersOf world.db).any (·.status == Status.paid)
    | _ => false

def declineAfterPaid (w : W) : Bool :=
  surelyPaid w.outside && w.proc.inbox.any fun
    | .inr (.inl (.webhook ⟨_, .requiresPaymentMethod, _⟩)) => true
    | _ => false

def chargedOnce (w : W) : Bool := chargesFor w.service 0 ≤ 1

def paidSucceeded (w : W) : Bool :=
  w.worlds.all fun world => (ordersOf world.db).all fun o =>
    o.status != Status.paid || w.things.any fun t =>
      t.params.order == o.id && t.state == .succeeded

/-- Whether, in some database the store may hold, the charge of order 0 is failed with the note
of a `401`, and `also` holds of that database. -/
def rejected (w : W) (also : Db → Bool := fun _ => true) : Bool :=
  w.worlds.any fun world =>
    ((world.db.rows charges.name).filterMap charges.ofRow).any
      (fun j => j.status == .failed && j.note == "401 ") && also world.db

def check (f : Faults) :=
  Check.search (shopModel [0] [.place "k" 0 5] f)
    ([ .always "no order is charged twice" chargedOnce,
      .always "an order paid has a payment that succeeded" paidSucceeded,
      .always "an order paid in every database the store may hold stays so" fun w =>
        !w.everPaid || surelyPaid w.outside,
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

def dstFaults : Faults :=
  { name := "two orders with crashes, restarts, reordering, store losses, and all Stripe answers"
    maxCrashes := 2, maxRestarts := 2, mayReorder := true, storeFails := true
    refusals := everyRefusal, statuses := [.succeeded, .requiresPaymentMethod], fires := [] }

/-- Step-based chaos-to-heal policy: injects crashes, restarts, reordering, and store faults during
the first `chaosSteps` steps, then suppresses fault injections so progress drains cleanly. -/
def dstPolicy (chaosSteps : Nat) : Check.Dst.Policy W ShopEvent := fun taken _ ev =>
  let isStoreFault : ShopEvent → Bool
    | .input (.inl (.store ⟨_, .failed _⟩)) | .input (.inl (.store ⟨_, .unknown⟩))
    | .input (.inr (.inr ⟨_, .failed _⟩)) | .input (.inr (.inr ⟨_, .unknown⟩)) => true
    | _ => false
  if taken < chaosSteps then
    match Worker.eventRole ev with
    | .progress => 10
    | .clock => 6
    | .input => if isStoreFault ev then 6 else 8
    | .fault => 8
  else
    match Worker.eventRole ev with
    | .progress => 16
    | .clock => 8
    | .input => if isStoreFault ev then 0 else 10
    | .fault => match ev with | .restart => 16 | _ => 0

def dstCheck (runs : Nat := 120) :=
  let ticks : List Int64 := [0, 100, 200, 300, 400, 500, 600, 700, 800, 900]
  let placed := [.place "k0" 0 5, .place "k1" 1 7]
  let bothPaid (w : W) : Bool :=
    w.worlds.any fun world =>
      let os := ordersOf world.db
      os.any (fun o => o.id == 0 && o.status == Status.paid)
        && os.any (fun o => o.id == 1 && o.status == Status.paid)
  Check.dstWithPolicy (shopModel ticks placed dstFaults)
    [ .always "no order is charged twice" fun w =>
        chargesFor w.service 0 ≤ 1 && chargesFor w.service 1 ≤ 1,
      .always "an order paid has a payment that succeeded" paidSucceeded,
      .always "an order paid in every database the store may hold stays so" fun w =>
        !w.everPaid || surelyPaid w.outside,
      .sometimes "both orders are paid in one run" bothPaid,
      .sometimes "a crash occurs" fun w => w.crashes > 0,
      .sometimes "a restart occurs" fun w => w.restarts > 0,
      .sometimes "a call to the store is not answered, and may still take effect" fun w =>
        w.worlds.any (!·.lost.isEmpty) ]
    (dstPolicy 60)
    { runs, maxSteps := 180, firstSeed := 0, swarm := false }

def dstChecked (runs : Nat := 120) : Lanes.Testing.Result :=
  let r := dstCheck runs
  .ofBool .check s!"payments (DST): {dstFaults.name}" r.ok
    (if r.ok then "" else r.renderModel (fun _ => "") reprStr)

/-! ## Over HTTP, on a database in memory -/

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

def webTests : List (String × Bool) :=
  let key (k : String) := [("Idempotency-Key", k)]
  let lb := Http.RouterLoopback.program (Web.router config settings) webProgram (now_ms := 1000 * 1000)
  let (lb, placed) := lb.postForm Web.Routes.placeOrder () [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, again) := lb.postForm Web.Routes.placeOrder () [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, other) := lb.postForm Web.Routes.placeOrder () [("order", "1"), ("amount", "500")] (key "k2")
  let (lb, keyless) := lb.postForm Web.Routes.placeOrder () [("order", "3"), ("amount", "500")]
  let (lb, free) := lb.postForm Web.Routes.placeOrder () [("order", "3"), ("amount", "0")] (key "k3")
  let (lb, negOrder) := lb.postForm Web.Routes.placeOrder () [("order", "-1"), ("amount", "500")] (key "kneg")
  let (lb, _) := lb.postForm Web.Routes.placeOrder () [("order", "2"), ("amount", "700")] (key "k4")
  let (lb, before) := lb.get Web.Routes.orderStatus 1
  let (lb, missing) := lb.get Web.Routes.orderStatus 3
  let (lb, forged) := lb.send (hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩))
  let (lb, late) := lb.send (hook (payment 1 500 .succeeded) 1301)
  let (lb, future) := lb.send (hook (payment 1 500 .succeeded) 699)
  let (lb, theirs) := lb.send (hook (payment 1 500 .succeeded otherShop))
  let (lb, _) := lb.send (hook (payment 1 501 .succeeded))
  let (lb, unpaid) := lb.get Web.Routes.orderStatus 1
  let (lb, noted) := lb.send (hook (payment 1 500 .succeeded) 1300)
  let (lb, paid) := lb.get Web.Routes.orderStatus 1
  let (lb, _) := lb.send (hook (payment 1 500 .requiresPaymentMethod))
  let (lb, stillPaid) := lb.get Web.Routes.orderStatus 1
  let (lb, _) := lb.send (hook (payment 2 700 .requiresPaymentMethod))
  let (lb, declined) := lb.get Web.Routes.orderStatus 2
  let (lb, _) := lb.send (hook (payment 2 700 .succeeded))
  let (lb, paidLater) := lb.get Web.Routes.orderStatus 2
  let (_, stranger) := lb.send (hook ⟨"pi_9", .succeeded, { amount := 5, currency := "usd", method := "pm_card_visa" }⟩)
  [ ("payments web: an order is placed under its key, once, and refused under another",
      said placed == (200, "placed\n") && said again == (200, "placed\n")
        && other.status == 409),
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
      let after (attempts : Int64) (a : Stripe.Answer) := config.jobs.finished 0 (job attempts) (classify a)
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

/-- The sequence `migrations/0001_shop.sql` creates, dropped with the tables so that the
migration runs again. -/
def ids : Postgres.Sql.Sequence := {}

open Std.Async in
def deployment (stripe : Fake) : Serve.Deployment :=
  { config := { jobs := { attempts_max := 4, lease_ms := 1000, backoff_ms := 50, backoff_max_ms := 200 }
                attempt_ms := 300, method := "pm_usBankAccount_processing", name := ⟨"test", by decide⟩ }
    web := settings, stripe := stripe.account
    server := { port := 0 }, poll_ms := 50 }

/-- The store a process of the shop starts on. -/
def database (pg : Postgres.Client.Config) (migrations : List (String × String)) :
    IO Postgres.Database := do
  return { pool := ← Postgres.Pool.new pg, migrations }

open Std.Async in
def flow (pg : Postgres.Client.Config) (migrations : List (String × String)) (stripe : Fake) :
    Async (List (String × Bool)) := do
  let d := deployment stripe
  let db1 ← database pg migrations
  let .ok first ← Serve.start db1 d
    | do db1.close; return [("payments on postgres: the shop starts", false)]
  let port := first.port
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
  let charged1 ← once 1 500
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
  first.stop
  db1.close
  let keys ← stripe.keys
  let db2 ← database pg migrations
  let .ok again2 ← Serve.start db2 d
    | do db2.close; return [("payments on postgres: the shop starts again", false)]
  -- Time for a charge that must not happen.
  Std.Async.sleep 400
  let port2 := again2.port
  let after ← askAt port2 { method := .get, path := ["orders", "1"] }
  again2.stop
  db2.close
  let restarted := (← stripe.keys).length == keys.length
  let db3 ← database pg migrations
  let .ok old ← Serve.start db3 { d with config := { d.config with key_ms := ⟨0, by decide⟩ } }
    | do db3.close; return [("payments on postgres: the shop starts a third time", false)]
  let port3 := old.port
  let late ← placeAt port3 "k4" 4 300
  -- Time for a charge that must not be sent.
  Std.Async.sleep 400
  old.stop
  db3.close
  let intents ← stripe.intents
  return [
    ("payments on postgres: an order placed twice under its key is charged once, at Stripe",
      placed == (200, "placed\n") && again == (200, "placed\n") && charged1
        && intents.head?.bind orderOf == some 1),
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

/-- Adding `runs` (`Shop.runs_keeps`), from every database of three charges made before it, under
their orders' keys or not. -/
def runsSearch : Find.Migration.Problem :=
  let works := [0, 1].map fun order => Value.text (chargePayload.encode { order, amount := 1, placed_ms := 0 })
  .of runs [{ name := "every job is under its order's key", holds := fun db => ∀ j ∈ charges.jobsBeforeRuns db, Keyed j }]
    [{ name := "every job is under its order's key, with runs",
       holds := fun db => ∀ j ∈ ((db.rows charges.name).filterMap charges.ofRow), Keyed j }]
    [charges.tableBeforeRuns]
    (reaches := [{ name := "a charge that has not run"
                   holds := fun db => ((db.rows charges.name).filterMap charges.ofRow).any (·.runs == 0) }])
    (only := [("charges", [("key", [.text (chargeKey 0), .text (chargeKey 1)]), ("work", works),
      ("status", [.int 0, .int 2]), ("lease", [.int 0]), ("attempts", [.int 0]), ("every_ms", [.int 0]),
      ("due_ms", [.int 0]), ("note", [.text ""]), ("created_at_ms", [.int 0])])])
    (pools := { ints := [0, 1], texts := ["a"] })

/-- The migrations make the declared tables: those `first` makes, then `runs`'s in place. -/
def migrationsDeclared : Bool :=
  let made := migrations.foldl (fun tables m => m.schema tables) []
  made.length == schema.length && schema.all made.contains

/-- `migrations/0001_shop.sql` against `first`, on PostgreSQL, from the database without tables: what
differs. -/
def firstCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let sql ← IO.FS.readFile "migrations/0001_shop.sql"
  let .ok s ← (Postgres.connect pg).block | return ["connects"]
  let result ← (Postgres.Typed.runMigration s [] {} sql (first.schema [])).block
  (s.close).block
  return match result with
    | .ok (catalog, got) => catalog ++ Postgres.Migration.differs first {} got
    | .error e => [e]

/-- `migrations/0002_runs.sql` against `runs`, on PostgreSQL, from each database the search tries:
what differs. -/
def runsCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let sql ← IO.FS.readFile "migrations/0002_runs.sql"
  let .ok s ← (Postgres.connect pg).block | return ["connects"]
  let p := runsSearch
  let mut wrong := []
  for sel in (Find.Migration.selections p.candidates p.rows_max).filter p.keyedSel do
    let db := p.dbOf sel
    match ← (Postgres.Typed.runMigration s [charges.tableBeforeRuns] db sql
        (runs.schema [charges.tableBeforeRuns])).block with
    | .ok (catalog, got) => wrong := wrong ++ catalog ++ Postgres.Migration.differs runs db got
    | .error e => wrong := wrong ++ [e]
  (s.close).block
  return wrong

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "payments on postgres" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := portText.toNat!.toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let errors ← (Postgres.Typed.reset pg schema (migrations.map (·.1)) [ids]).block
  unless errors.isEmpty do return [(s!"payments on postgres: the tables are dropped: {errors}", false)]
  let differs := (← firstCompared pg) ++ (← runsCompared pg)
  for d in differs.take 3 do IO.println s!"  {d}"
  let compared := ("payments: on PostgreSQL, migrations/0001_shop.sql makes what `first` gives, and \
    migrations/0002_runs.sql leaves what `runs` gives", differs.isEmpty)
  Lanes.block do
    let stripe ← Fake.start (hold_ms := 400)
    return compared :: (← try flow pg migrations stripe finally stripe.stop)

/-- The invariant of the store's transactions, the shop's and the worker's, tried from every
small database that satisfies it, reachable or not: two orders, and a job for each. `Keyed` reads
a job's key, work and period only, so the other columns take one value each (`every_ms` 0, a
job that runs once, which `Keyed` requires), and its status one open (pending, 0) and one closed
(failed, 2), so that the search has few rows and ends in seconds. -/
def found (rows_max work_max : Nat) : Find.Report :=
  let pools : Pools := { ints := [0, 1], texts := ["a"] }
  let works := [0, 1].map fun order => Value.text (chargePayload.encode { order, amount := 1, placed_ms := 0 })
  Find.Problem.run { Find.Problem.of (store config)
      [{ name := "every job is under its order's key", holds := charges.rows.Every Keyed }]
      schema (pools := pools) (now_ms := [0]) (seeds := [0]) (orders := [0])
      (only := [("charges", [("key", []), ("work", works), ("status", [.int 0, .int 2]), ("lease", [.int 0]),
        ("attempts", [.int 0]), ("every_ms", [.int 0]), ("due_ms", [.int 0]), ("note", [.text ""]),
        ("created_at_ms", [.int 0])]),
        ("placed", [("answer", [.text "1"]), ("created_at_ms", [.int 0])])])
      (isQuery := fun q => (storeQueries config q).isSome) with rows_max, work_max }

/-- `lake exe check find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [{ name := "every transaction keeps every job under its order's key", bounds := { rows_max := some 2, work_max := 600000 }
     run := fun b => found (b.rows_max.getD 2) b.work_max },
   runsSearch.toSearch "adding runs keeps every job under its order's key"]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  if args.contains "--large" then Lanes.Testing.report args (large.flatMap checked ++ [dstChecked 500])
  else Lanes.Testing.report args (small.flatMap checked ++ [dstChecked 120] ++ searches.map (·.result)
    ++ [← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Lanes.Testing.Result.tests (webTests
      ++ [("payments: the migrations make the declared tables", migrationsDeclared)] ++ (← live)))
