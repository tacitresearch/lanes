import Lanes
import Lanes.Check
import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite
import Lanes.Testing
import Tests.Service
import Tests.Expiry

/-!
`lake test`, in this order:

1. The proofs, built.
2. The shop over `Http.Loopback` (no socket): orders placed under idempotency keys, and
   signed, forged, late and other shops' webhooks; then over a server, the CLI and a worker-only
   replica on SQLite beside a fake Stripe, and with `LANES_POSTGRES=host:port`
   (`scripts/with-postgres`) the shop and its worker on PostgreSQL beside a fake Stripe.
3. The model checks: the shop in `Check.Service.model` (`Tests/Service.lean`), requests through
   its router, two charge workers and the payment service, searched exactly and simulated; and
   the worker's send decision beside a Stripe whose keys expire (`Tests/Expiry.lean`).
-/

open Lanes Lanes.Db Lanes.Db.Jobs Shop Shop.Tests

/-! ## Over HTTP, on a database in memory (`Http.Loopback`) -/

open Lanes.Http Shop.Testing.Stripe

/-- Whether `r` is what the shop's table says `s` is, with `status`: its body is the table's, and
its status both the table's and the one the API documents, so that a table changed is caught. -/
def says (r : Response) (s : Web.Said) (status : Nat := 200) : Bool :=
  r.status == status && r.status == s.response.status && r.body == s.response.body

/-- The payment the shop's `config` asks Stripe to make for `order` of `amount`, as the fake
holds it. -/
def payment (order amount : Int64) (status : Stripe.Status) (config : Shop.Config := config)
    (horder : 0 ≤ order := by decide) (hamount : 0 < amount := by decide) : Intent :=
  ⟨s!"pi_{order.toInt}", status, config.create ⟨⟨order, horder⟩, ⟨amount, hamount⟩, 0⟩⟩

/-- Another shop that charges the same account. -/
def otherShop : Shop.Config := { config with name := ⟨"other", by decide⟩ }

/-- The orders the tests place. -/
def one : OrderId := ⟨1, by decide⟩
def two : OrderId := ⟨2, by decide⟩

open Http.Loopback (fetch) in
/-- The routes on a database in memory: each request on the state the ones before it left. -/
def webTests : IO (List (String × Bool)) := pure <|
  let lb := { Http.Loopback.ofSchema (Web.router config) cmdHandler.run ShopDb.empty with
    now_ms := 1000 * 1000 }
  lb.session do
    let placed ← fetch (place "k1" 1 500)
    let again ← fetch (place "k1" 1 500)
    let mismatch ← fetch (place "k1" 1 999)
    let other ← fetch (place "k2" 1 500)
    let keyless ← fetch (placeRequest none (orderBody 3 500))
    let spaced ← fetch (placeRequest "k 3" (orderBody 3 500))
    let free ← fetch (placeRequest "k3" "{\"order\":3,\"amount\":0}")
    let negOrder ← fetch (placeRequest "kneg" "{\"order\":-1,\"amount\":500}")
    let negAmount ← fetch (placeRequest "kneg2" "{\"order\":5,\"amount\":-500}")
    let plain ← fetch { place "kplain" 5 500 with headers := [("idempotency-key", "kplain")] }
    let _ ← fetch (place "k4" 2 700)
    let before ← fetch (statusRequest 1)
    let missing ← fetch (statusRequest 3)
    let negMissing ← fetch (statusRequest (-1))
    let forged ← fetch (hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩))
    let late ← fetch (hook (payment 1 500 .succeeded) 1301)
    let future ← fetch (hook (payment 1 500 .succeeded) 699)
    -- Signed 300 s after it arrived, at the edge: taken, and about another shop's payment.
    let early ← fetch (hook (payment 1 500 .succeeded otherShop) 700)
    -- Signed, with no `Content-Type`: Stripe's all the same.
    let signed := hook (payment 1 500 .succeeded otherShop)
    let bare ← fetch { signed with headers := signed.headers.filter (·.1 != "content-type") }
    let theirs ← fetch (hook (payment 1 500 .succeeded otherShop))
    let otherAmount ← fetch (hook (payment 1 501 .succeeded))
    let unpaid ← fetch (statusRequest 1)
    let noted ← fetch (hook (payment 1 500 .succeeded) 1300)
    let paid ← fetch (statusRequest 1)
    let afterPaid ← fetch (hook (payment 1 500 .requiresPaymentMethod))
    let stillPaid ← fetch (statusRequest 1)
    let declines ← fetch (hook (payment 2 700 .requiresPaymentMethod))
    let declined ← fetch (statusRequest 2)
    let _ ← fetch (hook (payment 2 700 .succeeded))
    let paidLater ← fetch (statusRequest 2)
    let stranger ← fetch (hook ⟨"pi_9", .succeeded,
      { amount := 5, currency := ⟨"usd", by decide⟩, method := "pm_card_visa" }⟩)
    -- Signed over one body, sent with another.
    let swapped ← fetch { hook (payment 2 700 .requiresPaymentMethod) with
      body := (eventBody 0 (payment 2 700 .succeeded)).getD .empty }
    return [
      ("payments web: an order is placed under its key", says placed (.placed one)),
      ("payments web: the same order again under its key is answered placed again", says again (.placed one)),
      ("payments web: the order again under another key is refused", says other (Web.Said.place one .refused) 409),
      ("payments web: a key used again for another amount is refused",
        says mismatch (Web.Said.error (.keyPayloadMismatch ⟨"k1", by decide⟩)) 409),
      ("payments web: an order without a key is refused, saying so", says keyless (Web.Said.problem .noKey) 400),
      ("payments web: a key with a space is refused, saying so",
        says spaced (Web.Said.problem (.badKey .notVisible)) 400),
      ("payments web: an order of nothing is refused as a bad body", says free (Web.Said.problem (.badBody .malformed)) 400),
      ("payments web: an order of a negative id is refused as a bad body", says negOrder (Web.Said.problem (.badBody .malformed)) 400),
      ("payments web: an order of a negative amount is refused as a bad body",
        says negAmount (Web.Said.problem (.badBody .malformed)) 400),
      ("payments web: an order whose body is not declared JSON is refused 415",
        says plain (Web.Said.problem (.badBody .unsupportedMediaType)) 415),
      ("payments web: an order placed reads placed", says before (.read .placed)),
      ("payments web: an order not placed is not found", says missing (Web.Said.order none) 404),
      ("payments web: a negative id matches no route: the router's 404 for an unknown path",
        negMissing.status == 404
          && negMissing.body == (Http.formatError (statusRequest (-1)) 404 "not found").body),
      ("payments web: a webhook signed with another secret is refused", says forged Web.Said.unsigned 400),
      ("payments web: a webhook signed more than five minutes before it arrived is refused",
        says late Web.Said.unsigned 400),
      ("payments web: a webhook signed more than five minutes after it arrived is refused",
        says future Web.Said.unsigned 400),
      ("payments web: a webhook signed five minutes after it arrived is taken", says early (.took .ignored)),
      ("payments web: a signed webhook without a Content-Type is read", says bare (.took .ignored)),
      ("payments web: another shop's payment for an order of the same number is acknowledged and ignored",
        says theirs (.took .ignored)),
      ("payments web: a payment of another amount for the order changes nothing, and says so",
        says otherAmount (.took .unchanged)),
      ("payments web: no refused webhook, nor one of another shop or amount, pays the order",
        says unpaid (.read .placed)),
      ("payments web: Stripe's webhook that the payment succeeded says the order entered paid",
        says noted (.took (.entered .paid))),
      ("payments web: the payment succeeded pays the order", says paid (.read .paid)),
      ("payments web: a payment declined after its order is paid changes nothing, and says so",
        says afterPaid (.took .unchanged)),
      ("payments web: a payment declined after does not unpay it", says stillPaid (.read .paid)),
      ("payments web: Stripe's webhook that a payment was declined says its order entered declined",
        says declines (.took (.entered .declined))),
      ("payments web: a payment declined declines its order", says declined (.read .declined)),
      ("payments web: an order declined is paid when its payment succeeds after all", says paidLater (.read .paid)),
      ("payments web: an event about a payment that is no order's is acknowledged and ignored",
        says stranger (.took .ignored)),
      ("payments web: a webhook whose signature does not cover its body is refused",
        says swapped Web.Said.unsigned 400) ]

/-- How the worker reads Stripe's answers (`classify`), on answers as Stripe writes them. -/
def classifyTests : IO (List (String × Bool)) := pure <|
  let verdict (status : Nat) (body : String) := classify (Stripe.interpret { status, body := body.toUTF8 })
  [ ("payments: a 401 fails a charge at once, its note what Stripe answered",
      verdict 401 "{\"error\":{\"type\":\"invalid_request_error\"}}" == .fatal "401 invalid_request_error"),
    ("payments: a 400 fails a charge at once, its note Stripe's code",
      verdict 400 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"parameter_unknown\"}}"
        == .fatal "400 parameter_unknown"),
    ("payments: a 429 is tried again",
      verdict 429 "{\"error\":{\"type\":\"invalid_request_error\",\"code\":\"rate_limit\"}}"
        == .retry "429 rate_limit"),
    ("payments: a payment made is the charge done", classify (.made "pi_1" .requiresPaymentMethod) == .ok),
    ("payments: a repeat refused is tried again",
      classify (.refused 400 (some "idempotency_error")) == .retry "400 idempotency_error"),
    ("payments: an uncertain answer is tried again",
      classify (.uncertain 500 (some "api_error")) == .retry "500 api_error"),
    ("payments: an answer that is no error of Stripe's notes its status alone",
      classify (.uncertain 502 none) == .retry "502"),
    ("payments: of the rejections only a 429 is tried again: 400, 428, 430 and 499 fail the charge",
      [400, 428, 429, 430, 499].map (fun status => classify (.rejected status (some "x")))
        == [.fatal "400 x", .fatal "428 x", .retry "429 x", .fatal "430 x", .fatal "499 x"]),
    ("payments: a 429 before the last attempt leaves the charge due again, one at the last fails it, each with its note",
      let job (attempts : Int64) : Job Charge :=
        { id := 1, key := chargeKey ⟨1, by decide⟩, work := ⟨⟨1, by decide⟩, ⟨500, by decide⟩, 0⟩
          due_ms := 0, status := .pending, attempts, lease := 1 }
      let after (attempts : Int64) (a : Stripe.Answer) := config.jobs.finished 0 (job attempts) (classify a)
      (after 1 (.rejected 429 (some "rate_limit"))).status == .pending && (after 1 (.rejected 429 (some "rate_limit"))).note == "429 rate_limit"
        && (after 2 (.rejected 429 (some "rate_limit"))).status == .failed && (after 2 (.rejected 429 (some "rate_limit"))).note == "429 rate_limit"),
    ("payments: a webhook about the payment the shop made for a charge names that charge, and another shop's none",
      ([(⟨1, by decide⟩, ⟨500, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩),
          (⟨9007199254740993, by decide⟩, ⟨99999999, by decide⟩)] : List (OrderId × Amount)).all
        fun (order, amount) =>
          let c := config.create ⟨order, amount, 1764400000000⟩
          config.hook? ⟨"pi_1", .succeeded, c.amount, c.metadata⟩
              == some ⟨"pi_1", .succeeded, ⟨order, amount, 1764400000000⟩⟩
            && otherShop.hook? ⟨"pi_1", .succeeded, c.amount, c.metadata⟩ == none) ]

/-! ## What the shop is started with (`Shop.setup`) -/

/-- The variables every setup test sets: the two secrets and the payment method. -/
def required : Environment.Vars :=
  [("STRIPE_SECRET_KEY", "sk_test_key"), ("STRIPE_WEBHOOK_SECRET", "whsec_secret"),
    ("SHOP_PAYMENT_METHOD", "pm_card_visa")]

/-- What `setup` reads of `vars`, its problems rendered. -/
def setupOf (vars : Environment.Vars) : Except (List String) Setup :=
  (Environment.read setup vars).mapError (·.map (·.render))

/-- Whether `setup` refuses `vars` with exactly `problems`. -/
def refuses (vars : Environment.Vars) (problems : List String) : Bool :=
  match setupOf vars with
  | .error ps => ps == problems
  | .ok _ => false

/-- The reader's defaults, and each rule it keeps. -/
def setupTests : IO (List (String × Bool)) := pure <|
  [ ("payments setup: with only the required variables set, the shop charges in usd at Stripe's API as shop",
      match setupOf required with
      | .ok s => s.config.currency.val == "usd" && s.config.name == appName
          && s.stripe.origin == .api && s.config.method == "pm_card_visa"
          && s.config.webhookSecret.reveal == "whsec_secret"
      | .error _ => false),
    ("payments setup: STRIPE_URL names where the client calls, http on a loopback address",
      match setupOf (("STRIPE_URL", "http://127.0.0.1:12111") :: required) with
      | .ok s => s.stripe.origin == { host := "127.0.0.1", port := 12111, scheme := .http }
      | .error _ => false),
    ("payments setup: STRIPE_URL may name localhost over http",
      match setupOf (("STRIPE_URL", "http://localhost:12111") :: required) with
      | .ok s => s.stripe.origin == { host := "localhost", port := 12111, scheme := .http }
      | .error _ => false),
    ("payments setup: a STRIPE_URL that is no origin is refused",
      refuses (("STRIPE_URL", "https://api.stripe.com/v1") :: required)
        ["STRIPE_URL=\"https://api.stripe.com/v1\": not an origin, https://host[:port], or http:// to localhost or a loopback address"]),
    ("payments setup: a STRIPE_URL of http to a host other than localhost or a loopback address is refused",
      refuses (("STRIPE_URL", "http://api.stripe.com") :: required)
        ["STRIPE_URL=\"http://api.stripe.com\": not an origin, https://host[:port], or http:// to localhost or a loopback address"]),
    ("payments setup: a currency not three lower-case letters is refused",
      refuses (("SHOP_CURRENCY", "USD") :: required)
        ["SHOP_CURRENCY=\"USD\": not a three-letter ISO currency code in lower case, as usd"]),
    ("payments setup: a name with a colon is refused",
      refuses (("STRIPE_NAME", "a:b") :: required)
        ["STRIPE_NAME=\"a:b\": not a name of at most 200 characters with no colon"]),
    ("payments setup: without a payment method the shop does not start",
      refuses (required.filter (·.1 != "SHOP_PAYMENT_METHOD")) ["SHOP_PAYMENT_METHOD is not set"]),
    ("payments setup: a webhook secret the same as the account's key is refused without either being shown",
      refuses [("STRIPE_SECRET_KEY", "same"), ("STRIPE_WEBHOOK_SECRET", "same"),
          ("SHOP_PAYMENT_METHOD", "pm_card_visa")]
        ["STRIPE_WEBHOOK_SECRET: the same as STRIPE_SECRET_KEY: they must differ"]) ]

/-! ## What is not enqueued, and what each cause is answered -/

/-- The transaction's aborts, and their answers. -/
def enqueueErrorTests : IO (List (String × Bool)) := pure <|
  let order : OrderId := ⟨5, by decide⟩
  let ran {α : Type} (t : TxnM ShopDb ShopError α) (db : ShopDb) :=
    t.run {} (fun _ => 0) 0 db
  let strayCharge := match ran (ShopDb.chargesQueue.enqueueWithId
      { id := order.val, key := "stray", work := ⟨⟨9, by decide⟩, ⟨1, by decide⟩, 0⟩, due_ms := 0 }
      (chargeError order)) ShopDb.empty with
    | .ok (_, db, _) => some db
    | .error _ => none
  [ ("payments: an order whose charge id another job holds aborts as a charge taken",
      match strayCharge.map (ran (addOrder 0 order ⟨100, by decide⟩)) with
      | some (.error e) => e == .chargeTaken order
      | _ => false),
    ("payments: a charge with no headroom is a job too large", chargeError order .noHeadroom == .jobTooLarge),
    ("payments: an id taken is a charge taken", chargeError order .idTaken == .chargeTaken order),
    ("payments web: a charge taken is a 409", (Web.Said.error (.chargeTaken order)).response.status == 409),
    ("payments web: a job too large is a 422", (Web.Said.error .jobTooLarge).response.status == 422) ]

/-! ## `Loopback` and the server answer alike -/

/-- Requests that `Loopback` and a served shop must answer alike. -/
def parityRequests : List Request :=
  [ place "k1" 1 500,
    place "k1" 1 500,
    place "k1" 1 999,
    place "k2" 1 500,
    placeRequest none (orderBody 3 500),
    statusRequest 1,
    statusRequest 3,
    hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩),
    { method := .get, path := ["missing"] } ]

/-- `Loopback` and a server on a store in memory, sent `parityRequests` in order. -/
def parity : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new (migrations := migrations)
  try
    let .ok () ← mem.declareSchema ShopDb.schema
      | return [("payments: parity schema declared", false)]
    let server ← (Http.serve (Http.Site.serve (Web.router config) (mem.store ShopDb ShopError)
      cmdHandler.run) { port := 0, cores := 1 })
    let lb := Http.Loopback.ofSchema (Web.router config) cmdHandler.run ShopDb.empty
    let apart ← try Lanes.Testing.parity lb server.port parityRequests finally server.stop.block
    return [("payments: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]
  finally mem.close

/-! ## As it is served, on PostgreSQL and a fake Stripe -/

/-- The shop as the PostgreSQL tests serve it: a short lease and poll, and a test method that
leaves each payment processing, so that only a webhook settles it. -/
def served : Shop.Config :=
  { jobs := { attempts_max := 4, lease_ms := 1000, backoff_ms := 50, backoff_max_ms := 200 }
    attempt_ms := 300, poll_ms := 50, method := "pm_usBankAccount_processing"
    name := ⟨"test", by decide⟩, webhookSecret := config.webhookSecret }

/-- `store`, counting in `rounds` each round of a worker's that commits (`jobs.claim`). -/
def countingRounds (store : Db.Store ShopDb ShopError) (rounds : IO.Ref Nat) : Db.Store ShopDb ShopError :=
  { store with
    onRunner := { store.onRunner with
      txn := fun id moment c onDone => store.onRunner.txn id moment c fun o => do
        if c.1 == "jobs.claim" && o matches .ok _ then rounds.modify (· + 1)
        onDone o }
    claimSkipLocked := fun kind moment table maxAttempts nextDue limit =>
      (store.claimSkipLocked kind moment table maxAttempts nextDue limit).map fun act => do
        let o ← act
        if kind == "jobs.claim" && o matches .ok _ then rounds.modify (· + 1)
        return o }

open Std.Async in
/-- A shop started on PostgreSQL, and what the tests read of its store. -/
structure StartedShop where
  db : Postgres.Database
  running : Running
  /-- The order, if it is stored. -/
  getOrder : OrderId → Async (Option Shop.Order)
  /-- The job of the charge of an order, if it is there and reads. -/
  getCharge : OrderId → Async (Option (Job Charge))
  /-- The worker's rounds committed since the shop started. -/
  rounds : IO.Ref Nat

open Std.Async in
/-- Start the shop with `config` on PostgreSQL, charging at `stripe`. -/
def startShop (pg : Postgres.Client.Config) (config : Shop.Config) (stripe : Stripe.Account) :
    Async (Except String StartedShop) := do
  let db ← Postgres.Database.open
    { pool := ← Postgres.Pool.new pg { max := Postgres.fitMax 10 1 (← Lanes.Http.Cores.count {}) },
      migrations := Db.Migration.postgresFiles migrations,
      source := some { sequence := {} } }
  let problems ← db.prepareSchema ShopDb.schema
  unless problems.isEmpty do
    db.close
    return .error s!"prepareSchema failed: {problems}"
  let rounds ← IO.mkRef 0
  let store := countingRounds (db.store ShopDb ShopError) rounds
  let running ← App.start (Shop.writes config) (Web.router config) store { port := 0 }
    (workers := Serve.workers config stripe)
  let read {β : Type} (q : QueryM ShopDb ShopError (Option β)) : Async (Option β) := do
    match ← store.query "query" (← Moment.read) q with
    | .ok b => return b
    | _ => return none
  return .ok { db, running, rounds
               getOrder := fun id => read (ShopDb.ordersRef.get id)
               getCharge := fun id => read do return (← ShopDb.chargesRef.get id.val).bind ShopDb.chargesQueue.decodeJobRow }

open Std.Async in
/-- The shop on PostgreSQL beside the fake Stripe: charged once, through refusals, lost answers,
webhooks, a restart, and a key past its time. -/
def flow (pg : Postgres.Client.Config) (stripe : Fake) :
    Async (List (String × Bool)) := do
  let .ok first ← startShop pg served stripe.account
    | return [("payments on postgres: the shop starts", false)]
  let ask (port : UInt16) (r : Request) : Async Response := Client.fetch port r { timeout_ms := 5000 }
  let at1 := ask first.running.port
  let orderOf (i : Intent) : Option OrderId :=
    (served.hook? ⟨i.id, i.status, i.create.amount, i.create.metadata⟩).map (·.charge.order)
  let charged (order : OrderId) (amount : Nat) : Async Nat :=
    return ((← stripe.intents).filter fun i =>
      orderOf i == some order && i.create.amount == amount).length
  let once (order : OrderId) (amount : Nat) : Async Bool :=
    Lanes.Testing.waitFor 8000 (every_ms := 20) do return (← charged order amount) == 1
  let tell (id : String) (to : Stripe.Status) : Async (Option Response) := do
    let some body ← stripe.move id to | return none
    let t := (← Lanes.Clock.wallMs) / 1000
    return some (← at1 (Web.Routes.stripeWebhook.request () ()
      (signed served.webhookSecret t body) body))
  let three : OrderId := ⟨3, by decide⟩
  let placed ← at1 (place "k1" 1 500)
  let again ← at1 (place "k1" 1 500)
  let mismatch ← at1 (place "k1" 1 999)
  let charged1 ← once one 500
  -- `onChargeAnswered` saves Stripe's `pi_1` on the order, in the transaction that records the
  -- answer, before any webhook arrives.
  let saved ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    return ((← first.getOrder one).bind (·.stripeChargeId)) == some "pi_1"
  let waiting ← at1 (statusRequest 1)
  let told ← tell "pi_1" .succeeded
  let paid ← at1 (statusRequest 1)
  stripe.refuse 1
  discard <| at1 (place "k2" 2 700)
  let charged2 ← once two 700
  stripe.silence 1
  discard <| at1 (place "k3" 3 900)
  let lost ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    let seen ← stripe.keys
    return (seen.filter (· == seen.getLast?.getD "")).length ≥ 2 && seen.length ≥ 5
  let charged3 ← once three 900
  let declined ← tell "pi_2" .requiresPaymentMethod
  let order2 ← at1 (statusRequest 2)
  -- Every charge recorded done: no round can claim one again.
  let allDone ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    return (← [one, two, three].allM fun id => return ((← first.getCharge id).map (·.status)) == some .done)
  let jobs ← [one, two, three].mapM first.getCharge
  first.running.stop
  first.db.close
  let keys ← stripe.keys
  let .ok again2 ← startShop pg served stripe.account
    | return [("payments on postgres: the shop starts again", false)]
  -- A round of the restarted worker committed. A claim changes the row of each job it takes in
  -- its own transaction, so every job as it was means no attempt was started, and none will be.
  let polled ← Lanes.Testing.waitFor 8000 (every_ms := 20) do return (← again2.rounds.get) ≥ 1
  let unclaimed := (← [one, two, three].mapM again2.getCharge) == jobs
  let after ← ask again2.running.port (statusRequest 1)
  again2.running.stop
  again2.db.close
  let keysAfter ← stripe.keys
  let restarted := allDone && polled && unclaimed && keysAfter.length == keys.length
  let .ok old ← startShop pg { served with key_ms := ⟨0, by decide⟩ } stripe.account
    | return [("payments on postgres: the shop starts a third time", false)]
  let late ← ask old.running.port (place "k4" 4 300)
  -- The charge given up past its key's time fails at once, unsent.
  let gaveUp ← Lanes.Testing.waitFor 8000 (every_ms := 20) do
    return ((← old.getCharge ⟨4, by decide⟩).map (·.status)) == some .failed
  old.running.stop
  old.db.close
  let intents ← stripe.intents
  let keysAtEnd ← stripe.keys
  return [
    ("payments on postgres: an order placed twice under its key is answered placed twice",
      says placed (.placed one) && says again (.placed one)),
    ("payments on postgres: a key used again for another amount is refused",
      says mismatch (Web.Said.error (.keyPayloadMismatch ⟨"k1", by decide⟩)) 409),
    ("payments on postgres: an order placed twice under its key is charged once",
      charged1 && intents.head?.bind orderOf == some one),
    ("payments on postgres: Stripe's id is saved on the order before any webhook arrives", saved),
    ("payments on postgres: a charge answered is not an order paid", says waiting (.read .placed)),
    ("payments on postgres: Stripe's webhook pays it",
      (told.map (says · (.took (.entered .paid)))) == some true && says paid (.read .paid)),
    ("payments on postgres: a charge Stripe refuses for now is made again under the same key, once",
      charged2 && (keys.filter (· == keys.getD 1 "")).length == 2),
    ("payments on postgres: a charge whose answer is lost is made again under the same key, and Stripe makes one payment",
      lost && charged3 && intents.length == 3),
    ("payments on postgres: a webhook that the payment failed declines its order",
      (declined.map (says · (.took (.entered .declined)))) == some true && says order2 (.read .declined)),
    ("payments on postgres: after a restart the orders are as they were", says after (.read .paid)),
    ("payments on postgres: after a restart nothing is charged again", restarted),
    ("payments on postgres: an order past its key's time is placed", says late (.placed ⟨4, by decide⟩)),
    ("payments on postgres: a charge past its key's time is not sent",
      gaveUp && keysAtEnd.length == keys.length) ]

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

/-- The tests on PostgreSQL, when one is given. -/
def live : IO (List (String × Bool)) :=
  Postgres.Testing.withReset "payments on postgres" ShopDb.schema migrations fun pg => do
    let differs ← firstCompared pg
    for d in differs.take 3 do IO.println s!"  {d}"
    let compared := ("payments: on PostgreSQL, pinned migration DDL makes what `migrations` gives",
      differs.isEmpty)
    Lanes.block do
      let stripe ← Fake.start (hold_ms := 400)
      return compared :: (← try flow pg stripe finally stripe.stop)

/-! ## Operational modes: `shop cli` and `--worker-only` -/

/-- The CLI and the worker-only binary in turn on one SQLite file, which `Main` links, beside a
fake Stripe. -/
def opsTests : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  try
    let path := (dir / "payments_ops.db").toString
    let env : App.EnvConfig :=
      -- No origin: a worker-only replica on port 0 needs none.
      { host := "127.0.0.1", origin := none
        idle_ms := 10000, drain_ms := 1000
        database := some (Secret.mk s!"sqlite:{path}"), liveKey := none, uses := .store }
    let stripe ← Lanes.block (Fake.start (hold_ms := 400))
    try
      let lines ← IO.mkRef ([] : List String)
      -- Two charges a round, as the service model's one-a-round config does not exercise.
      let cfg := { Serve.app { env, stripe := stripe.account
                               config := { config with jobs := { config.jobs with batch_max := 2 }
                                                       poll_ms := 20 } } with
        stores := [Sqlite.App.store], cli := some (Serve.cli fun s => lines.modify (· ++ [s])) }
      let runOut (args : List String) : IO (UInt32 × List String) := do
        lines.set []
        let code ← App.run cfg args
        return (code, ← lines.get)
      let placed ← runOut ["cli", "place", "k_cli", "10", "1200"]
      let status ← runOut ["cli", "status", "10"]
      let missing ← runOut ["cli", "status", "999"]
      let negative ← runOut ["cli", "status", "-1"]
      let free ← runOut ["cli", "place", "k_free", "11", "0"]
      let (cBad, _) ← runOut ["cli", "unknown"]
      let ten : OrderId := ⟨10, by decide⟩
      -- Whether order 10 names its payment: what only Stripe's answer, recorded, leaves. Read
      -- through the sealed store handle.
      let charged : IO Bool := do
        let saved ← IO.mkRef false
        discard <| App.withStore cfg [] fun client => do
          if let .ok (some o) ← client.query (ShopDb.ordersRef.get ten) then
            saved.set o.stripeChargeId.isSome
          return 0
        saved.get
      let ops := [App.serverConfig.ops.readinessPath, App.serverConfig.ops.livenessPath,
        App.serverConfig.ops.metricsPath].filterMap id
      let seen ← IO.mkRef (none : Option (List Nat × Nat × Bool))
      let workerExit ← App.run
        { cfg with
          server := { App.serverConfig with port := 0, cores := 1, poll_ms := 20 }
          waitForStop := some fun srv => do
            let opsStatuses ← ops.mapM fun p => return (← Client.fetch srv.port (Ops.get p)).status
            let order ← Client.fetch srv.port (statusRequest 10)
            let chargedOk ← Lanes.block <| Lanes.Testing.waitFor 8000 (every_ms := 100) charged
            seen.set (some (opsStatuses, order.status, chargedOk))
            Lanes.block srv.stop }
        [App.workerOnlyFlag, "0"]
      let intents ← Lanes.block stripe.intents
      let worker := (← seen.get).getD ([], 0, false)
      return [
        ("payments cli: an order is placed", placed == (0, ["placed"])),
        ("payments cli: its status is read", status == (0, ["placed"])),
        ("payments cli: an order not placed is no order", missing == (1, ["no such order"])),
        ("payments cli: a negative id is an argument it does not take, as no route takes it",
          negative == (2, ["usage: shop cli status <order>, the order not negative"])),
        ("payments cli: an order of nothing is refused as arguments it does not take",
          free == (2, ["usage: shop cli place <key> <order> <amount>, the order not negative and the amount above zero"])),
        ("payments cli: a command it does not have is refused", cBad == 2),
        ("payments worker-only: it exits once stopped", workerExit == 0),
        ("payments worker-only: it serves the three ops endpoints", worker.1 == [200, 200, 200]),
        ("payments worker-only: it serves no public route", worker.2.1 == 404),
        ("payments worker-only: it charges the order placed", worker.2.2 && intents.length == 1) ]
    finally Lanes.block stripe.stop
  finally IO.FS.removeDirAll dir

/-- Whether the migrations make the tables `ShopDb` declares. -/
def migrationTests : IO (List (String × Bool)) :=
  pure [("payments: the migrations make the declared tables",
    Lanes.Testing.migrationsDeclare migrations ShopDb.schema)]

/-- `lake test` (`-- --large` searches the larger scenarios too): the proofs built, then the
tests, then the model checks (D7), each when its turn comes. -/
def main (args : List String) : IO UInt32 := do
  let large := args.contains "--large"
  let scenarios := if large then Shop.ServiceTests.small ++ Shop.ServiceTests.large
    else Shop.ServiceTests.small
  Lanes.Testing.run args
    [ .build "the proofs, their axiom gate, and the theorems applied to the runs checked"
        ["Proofs.Axioms", "Proofs.Checked"],
      .tests [webTests, classifyTests, setupTests, enqueueErrorTests, migrationTests, parity,
        opsTests, live],
      .results (Shop.ServiceTests.results scenarios),
      .checks [Shop.ServiceTests.dst (if large then 500 else 120)],
      .results Shop.ExpiryTests.results ]
