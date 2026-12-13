import Lanes
import Lanes.Check
import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import Tests.Fakes.Stripe
import Tests.Service
import Tests.Expiry

/-!
`lake test`.

1. The shop in `Check.Service.model` (`Tests/Service.lean`): requests through its router, two
   charge workers and the payment service, searched exactly and simulated.
2. The shop over `Http.Loopback` (no socket): orders placed under idempotency keys, and
   signed, forged, late and other shops' webhooks.
3. When `LANES_POSTGRES=host:port` is set: the shop and its worker on PostgreSQL beside a fake
   Stripe.
-/

open Lanes Lanes.Db Lanes.Db.Jobs Shop

def config : Shop.Config :=
  { jobs := { batch_max := 2, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

/-! ## Over HTTP, on a database in memory (`Http.Loopback`) -/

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

def statusJson (s : String) : String :=
  (ToJson.toJson (Web.StatusBody.mk s)).compress

def postOrder (lb : Http.Loopback ShopDb ShopError Cmd)
    (order amount : Int64) (headers : List (String × String) := []) :=
  lb.send {
    method := .post, path := ["orders"]
    headers := ("content-type", "application/json") :: headers
    body := (ToJson.toJson (Web.PlaceOrderBody.mk order amount)).compress.toUTF8 }

def getStatus (lb : Http.Loopback ShopDb ShopError Cmd)
    (order : Nat) :=
  lb.send { method := .get, path := ["orders", toString order] }

def webTests : List (String × Bool) :=
  let key (k : String) := [("Idempotency-Key", k)]
  let lb := { Http.Loopback.ofSchema (Web.router config settings) cmdHandler.run ShopDb.empty with
    now_ms := 1000 * 1000 }
  let (lb, placed) := postOrder lb 1 500 (key "k1")
  let (lb, again) := postOrder lb 1 500 (key "k1")
  let (lb, mismatch) := postOrder lb 1 999 (key "k1")
  let (lb, other) := postOrder lb 1 500 (key "k2")
  let (lb, keyless) := postOrder lb 3 500
  let (lb, free) := postOrder lb 3 0 (key "k3")
  let (lb, negOrder) := postOrder lb (-1) 500 (key "kneg")
  let (lb, _) := postOrder lb 2 700 (key "k4")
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
      said placed == (200, statusJson "placed") && said again == (200, statusJson "placed")
        && other.status == 409),
    ("payments web: reusing an Idempotency-Key with a different payload returns 409",
      mismatch.status == 409),
    ("payments web: an order without a key, negative order id, or for nothing is refused",
      keyless.status == 400 && free.status == 400 && negOrder.status == 400 && missing.status == 404),
    ("payments web: a webhook with another secret, too late, or too far in the future pays nothing",
      forged.status == 400 && late.status == 400 && future.status == 400
        && said before == (200, statusJson "placed") && said unpaid == (200, statusJson "placed")),
    ("payments web: another shop's payment for an order of the same number, and a payment of another amount, pay nothing",
      said theirs == (200, statusJson "ignored") && said unpaid == (200, statusJson "placed")),
    ("payments web: Stripe's webhook that the payment succeeded pays the order, for good",
      said noted == (200, statusJson "noted") && said paid == (200, statusJson "paid")
        && said stillPaid == (200, statusJson "paid")),
    ("payments web: an order declined is paid when its payment succeeds after all",
      said declined == (200, statusJson "declined") && said paidLater == (200, statusJson "paid")),
    ("payments web: an event about a payment that is no order's is acknowledged, with nothing done",
      said stranger == (200, statusJson "ignored")),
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

/-! ## What is not enqueued, and what each cause is answered -/

def enqueueErrorTests : List (String × Bool) :=
  let ran {α : Type} (t : TxnM ShopDb ShopError α) (db : ShopDb) (id : Int64 := 7) :=
    t.run {} (fun _ => id) 0 db
  let after {α : Type} (t : TxnM ShopDb ShopError α) (db : ShopDb) : ShopDb :=
    match ran t db with
    | .ok (_, db', _) => db'
    | .error _ => db
  let aborts {α : Type} (r : Except ShopError α) (e : ShopError) : Bool :=
    match r with
    | .error e' => e' == e
    | .ok _ => false
  let strayCharge := after
    (charges.enqueueWithId { id := 5, key := "stray", work := ⟨9, 1, 0⟩, due_ms := 0 } (chargeError 5))
    ShopDb.empty
  let scheduled := after (scheduleJob "a" "a" 10) ShopDb.empty
  let huge := String.ofList (List.replicate Sql.Table.rowBytes_max 'a')
  let status (e : ShopError) := (Web.onOutcome (.aborted e)).status
  [ ("payments: an order whose charge id another job holds aborts as a charge taken",
      aborts (ran (addOrder 0 5 100) strayCharge) (.chargeTaken 5)),
    ("payments: a schedule drawn the id of another aborts as a collision, and is stored under a free one",
      aborts (ran (scheduleJob "b" "b" 10) scheduled) .idCollision
        && (ran (scheduleJob "b" "b" 10) scheduled 8 matches .ok (.noted, _, _))
        && (ran (scheduleJob "a" "b" 10) scheduled matches .ok (.noted, _, _))),
    ("payments: a schedule too large for its row, and one that never repeats, abort as such",
      aborts (ran (scheduleJob "big" huge 10) ShopDb.empty) .jobTooLarge
        && aborts (ran (scheduleJob "b" "b" 0) ShopDb.empty) .periodNotPositive),
    ("payments web: a charge taken is a 409, a job too large and a period not positive a 422, a collision a 503",
      [.chargeTaken 5, .jobTooLarge, .periodNotPositive, .idCollision].map status == [409, 422, 422, 503]) ]

/-! ## `Loopback` and the server answer alike -/

def parityRequests : List Request :=
  let order (id amount : Int64) (headers : List (String × String)) : Request :=
    { method := .post, path := ["orders"]
      headers := ("content-type", "application/json") :: headers
      body := (ToJson.toJson (Web.PlaceOrderBody.mk id amount)).compress.toUTF8 }
  [ order 1 500 [("idempotency-key", "k1")],
    order 1 500 [("idempotency-key", "k1")],
    order 1 999 [("idempotency-key", "k1")],
    order 1 500 [("idempotency-key", "k2")],
    order 3 500 [],
    { method := .get, path := ["orders", "1"] },
    { method := .get, path := ["orders", "3"] },
    hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩),
    { method := .get, path := ["missing"] } ]

def parity : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new (migrations := migrations)
  try
    let .ok () ← mem.declareSchema ShopDb.schema
      | return [("payments: parity schema declared", false)]
    let server ← (Http.serve (Http.Site.serve (Web.router config settings) (mem.store ShopDb ShopError)
      cmdHandler.run) { port := 0, cores := 1 })
    let lb := Http.Loopback.ofSchema (Web.router config settings) cmdHandler.run ShopDb.empty
    let apart ← Lanes.Testing.parity lb server.port parityRequests
    server.stop.block
    return [("payments: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]
  finally mem.close

/-! ## As it is served, on PostgreSQL and a fake Stripe -/

structure Deployment where
  config : Shop.Config
  stripe : Stripe.Account
  server : ServerConfig
  poll_ms : Nat

def deployment (stripe : Fake) : Deployment :=
  { config := { jobs := { attempts_max := 4, lease_ms := 1000, backoff_ms := 50, backoff_max_ms := 200 }
                attempt_ms := 300, method := "pm_usBankAccount_processing", name := ⟨"test", by decide⟩ }
    stripe := stripe.account, server := { port := 0 }, poll_ms := 50 }

open Std.Async in
structure StartedShop where
  db : Postgres.Database
  running : Running
  getOrder : Int64 → Async (Option Shop.Order)

open Std.Async in
def startShop (pg : Postgres.Client.Config) (d : Deployment) :
    Async (Except String StartedShop) := do
  let db ← Postgres.Database.open
    { pool := ← Postgres.Pool.new pg,
      migrations := Db.Migration.postgresFiles migrations,
      source := some { sequence := {} } }
  let problems ← db.prepareSchema ShopDb.schema
  unless problems.isEmpty do
    db.close
    return .error s!"prepareSchema failed: {problems}"
  let store := db.store ShopDb ShopError
  let running ← App.start (Shop.spec d.config d.poll_ms)
    (Web.router d.config settings) store d.server
    (workers := Serve.workers d.config d.stripe (poll_ms := d.poll_ms))
  let getOrder (id : Int64) : Async (Option Shop.Order) := do
    match ← store.query "query" (← Moment.read) (orderQuery id) with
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
    let answer := (← Client.exchange { host := "127.0.0.1", port, request := r } { timeout_ms := 5000 }).toOption
    return (Lanes.Testing.status answer, Lanes.Testing.text answer)
  let placeAt (port : UInt16) (key : String) (order amount : Int64) : Async (Nat × String) :=
    askAt port { method := .post, path := ["orders"]
                 headers := [("idempotency-key", key), ("content-type", "application/json")]
                 body := (ToJson.toJson (Web.PlaceOrderBody.mk order amount)).compress.toUTF8 }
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
  -- Lease-fenced `onChargeAnswered` persists Stripe's actual `pi_1` id on `orders` before any webhook arrives.
  let chargeRecorded ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    match ← first.getOrder 1 with
    | some o => return o.stripeChargeId == some "pi_1"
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
      placed == (200, statusJson "placed") && again == (200, statusJson "placed") && mismatch.1 == 409 && charged1
        && intents.head?.bind orderOf == some 1),
    ("payments on postgres: atomic onChargeFinished records stripe_charge_id on orders before webhook arrives",
      chargeRecorded),
    ("payments on postgres: a charge answered is not an order paid; Stripe's webhook pays it",
      waiting == (200, statusJson "placed") && told == (200, statusJson "noted") && paid == (200, statusJson "paid")),
    ("payments on postgres: a charge Stripe refuses for now is made again under the same key, once",
      charged2 && (keys.filter (· == keys.getD 1 "")).length == 2),
    ("payments on postgres: a charge whose answer is lost is made again under the same key, and Stripe makes one payment",
      lost && charged3 && intents.length == 3),
    ("payments on postgres: a webhook that the payment failed declines its order",
      declined == (200, statusJson "noted") && order2 == (200, statusJson "declined")),
    ("payments on postgres: after a restart the orders are as they were and nothing is charged again",
      after == (200, statusJson "paid") && restarted),
    ("payments on postgres: a charge past its key's time is not sent",
      late == (200, statusJson "placed") && (← stripe.keys).length == keys.length) ]

/-- The pinned migrations make the declared tables and compile to PostgreSQL and SQLite DDL. -/
def migrationsDeclared : Bool :=
  let made := migrations.foldl (fun s m => m.schema s) []
  made.length == ShopDb.schema.length && ShopDb.schema.all made.contains
    && (Db.Migration.postgresFiles migrations).all (fun (_, sql) => !sql.isEmpty)
    && (Db.Migration.sqliteFiles migrations).all (fun (_, sql) => !sql.isEmpty)

/-- Pinned migration SQL against `Db.Migration.ofOps` on PostgreSQL, from the database without tables. -/
def firstCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let [first] := migrations | return ["expected single initial migration"]
  let [(_, sql)] := Db.Migration.postgresFiles migrations | return ["expected single postgres migration file"]
  let db ← Postgres.Database.open { pool := ← Postgres.Pool.new pg { max := 1 } }
  let result ← (db.script (Postgres.runMigration [] {} sql (first.schema []))).block
  db.close.block
  return match result with
    | .ok (.ok (catalog, got)) => catalog ++ Postgres.Migration.differs first {} got
    | .ok (.error e) => [e]
    | .failed _ | .unknown _ => ["connects"]
    | .aborted e => nomatch e

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "payments on postgres" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let some port := portText.toNat?.filter (· < 65536)
    | return [("LANES_POSTGRES port is valid", false)]
  let pg : Postgres.Client.Config :=
    { host, port := port.toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let errors ← (Postgres.Database.once pg
    (Postgres.reset ShopDb.schema (migrations.map (·.name)) [{}])).block
  unless errors.isEmpty do return [(s!"payments on postgres: the tables are dropped: {errors}", false)]
  let differs ← firstCompared pg
  for d in differs.take 3 do IO.println s!"  {d}"
  let compared := ("payments: on PostgreSQL, pinned migration DDL makes what `migrations` gives",
    differs.isEmpty)
  Lanes.block do
    let stripe ← Fake.start (hold_ms := 400)
    return compared :: (← try flow pg stripe finally stripe.stop)

/-! ## Operational modes: `App.withStore` CLI, `--worker-only`, and recurring `every_ms` schedules -/

def opsTests : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new (migrations := migrations)
  try
    let .ok () ← mem.declareSchema ShopDb.schema
      | return [("payments ops: memory schema declared", false)]
    let sharedBackend : App.LinkedStore ShopDb ShopError :=
      { serves := .postgres
        named := fun _ => pure true
        naming := "shared-memory"
        withOpened := fun _ _ _ liveTables _ _ body =>
          .ok <$> body (mem.store ShopDb ShopError liveTables) { listen := mem.listen } }
    let env : App.EnvConfig :=
      { host := "127.0.0.1", origin := some "http://127.0.0.1"
        idle_ms := 10000, drain_ms := 1000
        database := some (Secret.mk "shared-memory"), liveKey := none }
    let stripe ← Lanes.block (Fake.start (hold_ms := 400))
    try
      let scheduleTicks ← IO.mkRef (0 : Nat)
      let cfg := Serve.appConfig config stripe.account settings
        (stores := [sharedBackend]) (env := some env) (poll_ms := 20)
        (onSchedule := fun _ => do scheduleTicks.modify (· + 1))
      let runOut (args : List String) : IO (UInt32 × List String) := do
        let lines ← IO.mkRef ([] : List String)
        let code ← Serve.run cfg args (fun s => lines.modify (· ++ [s]))
        return (code, ← lines.get)
      let (cPlace, outPlace) ← runOut ["cli", "place", "k_cli", "10", "1200"]
      let (cStatus, outStatus) ← runOut ["cli", "status", "10"]
      let (cMissing, outMissing) ← runOut ["cli", "status", "999"]
      let (cSched, outSched) ← runOut ["cli", "schedule", "reconcile", "25"]
      let (cBad, _) ← runOut ["cli", "unknown"]
      let workerCheckRef ← IO.mkRef (false, false, false, false)
      let workerExit ← Serve.run
        { cfg with
          server := { App.serverConfig with port := 0, cores := 1, poll_ms := 20 }
          waitForStop := some fun srv => do
            let ready ← Client.fetch srv.port { method := .get, path := ["readyz"] }
            let health ← Client.fetch srv.port { method := .get, path := ["healthz"] }
            let metrics ← Client.fetch srv.port { method := .get, path := ["metrics"] }
            let pubOrder ← Client.fetch srv.port { method := .get, path := ["orders", "10"] }
            let store := mem.store ShopDb ShopError
            let chargedOk ← Lanes.block <| Lanes.Testing.waitFor 5000 (every_ms := 20) do
              match ← store.query "q" (← Moment.read) (orderQuery 10) with
              | .ok (some o) => return o.stripeChargeId.isSome
              | _ => return false
            let schedOk ← Lanes.block <| Lanes.Testing.waitFor 5000 (every_ms := 20) do
              match ← store.query "q" (← Moment.read) (scheduleQuery "reconcile") with
              | .ok (some j) => return j.status == .pending && j.every_ms == 25 && j.runs ≥ 2
              | _ => return false
            let opsOk := ready.status == 200 && health.status == 200 && metrics.status == 200
            let pub404 := pubOrder.status == 404
            workerCheckRef.set (opsOk, pub404, chargedOk, schedOk)
            Lanes.block srv.stop }
        ["--worker-only", "0"]
      let (opsOk, pub404, chargedOk, schedOk) ← workerCheckRef.get
      let ticks ← scheduleTicks.get
      let intents ← Lanes.block stripe.intents
      return [
        ("payments cli: App.withStore runs place, status, schedule, and refuses bad args",
          cPlace == 0 && outPlace == ["placed"]
            && cStatus == 0 && outStatus == ["placed"]
            && cMissing == 1 && outMissing == ["no such order"]
            && cSched == 0 && outSched == ["noted"]
            && cBad == 2),
        ("payments worker-only: serves ops endpoints, answers 404 on public routes, and drains outbox",
          workerExit == 0 && opsOk && pub404 && chargedOk && intents.length == 1),
        ("payments schedules: recurring every_ms job runs repeatedly and stays pending",
          schedOk && ticks ≥ 2) ]
    finally Lanes.block stripe.stop
  finally mem.close

def main (args : List String) : IO UInt32 := do
  if args.contains "--large" then
    Lanes.Testing.report args
      (Shop.ServiceTests.results (Shop.ServiceTests.small ++ Shop.ServiceTests.large)
        ++ [Shop.ServiceTests.dst 500] ++ Shop.ExpiryTests.results)
  else Lanes.Testing.report args (Shop.ServiceTests.results ++ [Shop.ServiceTests.dst 120]
    ++ Shop.ExpiryTests.results
    ++ [← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Lanes.Testing.Result.tests (webTests ++ enqueueErrorTests
      ++ [("payments: the migrations make the declared tables", migrationsDeclared)]
      ++ (← parity) ++ (← opsTests) ++ (← live)))
