import Lanes
import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import Lanes.Services.Stripe.Testing

/-!
`lake test`. First the model checks of the shop (Lanes rule 5.1): its worker beside the store's
model, with the shop's transactions running at any moment, and the payment model. One order:
its charge answered with a payment being processed, a `401`, a `429`, a `500`, `unknown` or
never; webhooks that it
succeeded or was declined for every payment the service may have made, in any order, each
delivered at most once, and that it succeeded for payments the shop never heard of; a restart.
No order is charged twice, an order paid has a payment that succeeded, and an order is paid. A
charge is failed by a rejection, and one so failed has its order paid: the model reads a
rejection as `unknown`, after which the payment may exist.
Retries are checked of the worker itself (`Tests/Worker.lean`); at most once is proved, with
retries and restarts (`Shop.charged_at_most_once`).

Then the shop over HTTP on a database in memory (`Http.Loopback`): orders placed under keys,
and webhooks signed, forged, late, repeated, of another amount, and about the payment another
shop of the account made for an order of the same number.

Then, when `LANES_POSTGRES=host:port` names a PostgreSQL (`scripts/postgres-test-server`), the
shop as it is served, on it and on a fake Stripe (`Lanes/Services/Stripe/Testing.lean`): each
order is charged once, under one key, when Stripe refuses the first attempt and when its answer
is lost; an order is paid by Stripe's webhook alone; after a restart nothing is charged again;
and a charge past its key's time is not sent.
-/

open Lanes Lanes.Db Lanes.Db.Jobs Shop

instance : sig.Inspect := {}

def config : Shop.Config :=
  { jobs := { batch_max := 2, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

instance : (worker config).Inspect := {}

/-- The clock and the customers: the times still to tick, the orders still to place, and the
attempts the worker made, which the service may answer. -/
structure Driver where
  ticks : List Int64
  toPlace : List Action
  attempts : List (Int64 × Int64) := []
  deriving DecidableEq, Hashable

instance : BEq Driver := instBEqOfDecidableEq

def driver (ticks : List Int64) (toPlace : List Action) : Outside sig Driver where
  init := { ticks, toPlace }
  allow d
    | .tick t _ => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .submit a => if a ∈ d.toPlace then some { d with toPlace := d.toPlace.erase a } else none
    | _ => none
  observe d
    | .run run lease _ _ =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | _ => d

abbrev Held := Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)

abbrev D := (Driver × Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)) × Held

instance : DecidableEq Held := inferInstance

instance : DecidableEq (Driver × Db.State (Action ⊕ Req) (Reply ⊕ Ans Charge)) := inferInstance

instance : BEq D := instBEqOfDecidableEq

def theWorld (ticks : List Int64) (toPlace : List Action) : Outside sig D :=
  world (driver ticks toPlace) {} config (Db.empty schema) 1

def statuses : List Payments.Status := [.succeeded, .requiresPaymentMethod]

def samples (d : D) : List (Worker.In Action Reply Charge Stripe.Answer) :=
  let model := d.2.server
  let things := model.inner.inner.things
  let fresh := s!"pi_{things.length + 7}"
  d.1.1.ticks.head?.toList.map (.tick · 0) ++ d.1.1.toPlace.map .submit
    ++ Db.samples (store config) Worker.storePort false false d.1.2
    ++ d.1.1.attempts.flatMap (fun (id, lease) =>
      ([.made fresh .processing, .rejected 401 "", .rejected 429 "", .uncertain 500 ""].map
        fun a => Worker.In.ran id lease (.answer a)) ++ [.ran id lease .unknown])
    ++ things.flatMap (fun t => statuses.map fun st => .submit (.webhook ⟨t.id, st, t.params⟩))
    ++ model.inner.inner.unseen.map fun (_, p) => .submit (.webhook ⟨fresh, .succeeded, p⟩)

abbrev W := Lanes.World (worker config) D

def ordersOf (db : Db) : List Shop.Order := (db.rows orders.table.name).filterMap orders.ofRow

def chargedOnce (w : W) : Bool := chargesFor w.driver.2 0 ≤ 1

def paidSucceeded (w : W) : Bool :=
  w.driver.1.2.worlds.all fun world => (ordersOf world.db).all fun o =>
    o.status != Status.paid || w.driver.2.server.inner.inner.things.any fun t =>
      t.params.order == o.id && t.state == .succeeded

/-- Whether, in some database the store may hold, the charge of order 0 is failed with the note
of a `401`, and `also` holds of that database. -/
def rejected (w : W) (also : Db → Bool := fun _ => true) : Bool :=
  w.driver.1.2.worlds.any fun world =>
    ((world.db.rows charges.name).filterMap charges.ofRow).any (fun j => j.status == .failed && j.note == "401 ") && also world.db

def check :=
  Check.system (worker config)
    { env := { mayRestart := true }
      driver := (theWorld [0] [.place "k" 0 5]).driver samples
      maxRestarts := 1 }
    [ .always "no order is charged twice" chargedOnce,
      .always "an order paid has a payment that succeeded" paidSucceeded,
      .sometimes "an order is paid" fun w => w.driver.1.2.worlds.any fun world =>
        (ordersOf world.db).any (·.status == Status.paid),
      .sometimes "a charge is failed by a rejection" (rejected ·),
      .sometimes "a charge is failed by a rejection and its order is paid" (rejected · fun db =>
        (ordersOf db).any (·.status == Status.paid)) ]
    {}

/-! ## Over HTTP, on a database in memory -/

open Lanes.Http Lanes.Testing.Stripe

def settings : Web.Settings := { webhookSecret := ⟨"whsec_test"⟩ }

def payment (order amount : Int64) (status : Payments.Status) (config : Shop.Config := config) : Intent :=
  ⟨s!"pi_{order.toInt}", status, config.create ⟨order, amount, 0⟩⟩

/-- Another shop that charges the same account. -/
def otherShop : Shop.Config := { config with name := ⟨"other", by decide⟩ }

/-- Stripe's webhook about `i`, signed with `secret` at 1000, as the server hands it on when it
arrived at `arrived_s`. -/
def hook (i : Intent) (arrived_s : Nat := 1000) (secret : Secret := settings.webhookSecret) : Request :=
  Web.stamp arrived_s (webhook secret 1000 ["stripe", "webhook"] ((eventBody 0 i).getD .empty))

def said (r : Except String Response) : Option (Nat × String) :=
  r.toOption.map fun r => (r.status, (String.fromUTF8? r.body).getD "")

def webTests : List (String × Bool) :=
  let key (k : String) := [("Idempotency-Key", k)]
  let lb := Http.Loopback.handler (Web.bridge config settings) (store config) (Db.empty schema)
  let (lb, placed) := lb.post ["orders"] [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, again) := lb.post ["orders"] [("order", "1"), ("amount", "500")] (key "k1")
  let (lb, other) := lb.post ["orders"] [("order", "1"), ("amount", "500")] (key "k2")
  let (lb, keyless) := lb.post ["orders"] [("order", "3"), ("amount", "500")]
  let (lb, free) := lb.post ["orders"] [("order", "3"), ("amount", "0")] (key "k3")
  let (lb, _) := lb.post ["orders"] [("order", "2"), ("amount", "700")] (key "k4")
  let (lb, before) := lb.get ["orders", "1"]
  let (lb, missing) := lb.get ["orders", "3"]
  let (lb, forged) := lb.send (hook (payment 1 500 .succeeded) (secret := ⟨"whsec_other"⟩))
  let (lb, late) := lb.send (hook (payment 1 500 .succeeded) 1301)
  let (lb, unstamped) := lb.send (webhook settings.webhookSecret 1000 ["stripe", "webhook"]
    ((eventBody 0 (payment 1 500 .succeeded)).getD .empty))
  let (lb, theirs) := lb.send (hook (payment 1 500 .succeeded otherShop))
  let (lb, _) := lb.send (hook (payment 1 501 .succeeded))
  let (lb, unpaid) := lb.get ["orders", "1"]
  let (lb, noted) := lb.send (hook (payment 1 500 .succeeded) 1300)
  let (lb, paid) := lb.get ["orders", "1"]
  let (lb, _) := lb.send (hook (payment 1 500 .requiresPaymentMethod))
  let (lb, stillPaid) := lb.get ["orders", "1"]
  let (lb, _) := lb.send (hook (payment 2 700 .requiresPaymentMethod))
  let (lb, declined) := lb.get ["orders", "2"]
  let (lb, _) := lb.send (hook (payment 2 700 .succeeded))
  let (lb, paidLater) := lb.get ["orders", "2"]
  let (_, stranger) := lb.send (hook ⟨"pi_9", .succeeded, { amount := 5, currency := "usd", method := "pm_card_visa" }⟩)
  [ ("payments web: an order is placed under its key, once, and refused under another",
      said placed == some (200, "placed\n") && said again == some (200, "placed\n")
        && (said other).map (·.1) == some 409),
    ("payments web: an order without a key, or for nothing, is refused",
      (said keyless).map (·.1) == some 400 && (said free).map (·.1) == some 400
        && (said missing).map (·.1) == some 404),
    ("payments web: a webhook with another secret, one too late and one whose arrival is not known pay nothing",
      (said forged).map (·.1) == some 400 && (said late).map (·.1) == some 400
        && (said unstamped).map (·.1) == some 500 && said before == some (200, "placed\n")
        && said unpaid == some (200, "placed\n")),
    ("payments web: another shop's payment for an order of the same number, and a payment of another amount, pay nothing",
      said theirs == some (200, "ignored\n") && said unpaid == some (200, "placed\n")),
    ("payments web: Stripe's webhook that the payment succeeded pays the order, for good",
      said noted == some (200, "noted\n") && said paid == some (200, "paid\n")
        && said stillPaid == some (200, "paid\n")),
    ("payments web: an order declined is paid when its payment succeeds after all",
      said declined == some (200, "declined\n") && said paidLater == some (200, "paid\n")),
    ("payments web: an event about a payment that is no order's is acknowledged, with nothing done",
      said stranger == some (200, "ignored\n")),
    ("payments web: the time a client says a request arrived is dropped",
      (Web.stamp 9 { method := .post, path := [], headers := [(Web.arrivedHeader, "1")] }).headers
        == [(Web.arrivedHeader, "9")]),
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

/-- The sequence the charges' ids are drawn from, which a migration creates. -/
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
  return { pool := ← Postgres.Pool.new pg, migrations, source := some (← Postgres.Typed.Source.new ids) }

open Std.Async in
def flow (pg : Postgres.Client.Config) (migrations : List (String × String)) (stripe : Fake) :
    Async (List (String × Bool)) := do
  let d := deployment stripe
  let .ok first ← Serve.start (← database pg migrations) d | return [("payments on postgres: the shop starts", false)]
  let some port := first.port | return [("payments on postgres: the server reports its port", false)]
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
    ask (webhook settings.webhookSecret (← Serve.nowSeconds) ["stripe", "webhook"] body)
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
  let keys ← stripe.keys
  let .ok again2 ← Serve.start (← database pg migrations) d | return [("payments on postgres: the shop starts again", false)]
  -- Time for a charge that must not happen.
  Std.Async.sleep 400
  let some port2 := again2.port | return [("payments on postgres: the server reports its port again", false)]
  let after ← askAt port2 { method := .get, path := ["orders", "1"] }
  again2.stop
  let restarted := (← stripe.keys).length == keys.length
  let .ok old ← Serve.start (← database pg migrations) { d with config := { d.config with key_ms := ⟨0, by decide⟩ } }
    | return [("payments on postgres: the shop starts a third time", false)]
  let some port3 := old.port | return [("payments on postgres: the server reports its port a third time", false)]
  let late ← placeAt port3 "k4" 4 300
  -- Time for a charge that must not be sent.
  Std.Async.sleep 400
  old.stop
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
      ("due_ms", [.int 0]), ("note", [.text ""])])])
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
      schema (pools := pools) (now_ms := [0])
      (only := [("charges", [("key", []), ("work", works), ("status", [.int 0, .int 2]), ("lease", [.int 0]),
        ("attempts", [.int 0]), ("every_ms", [.int 0]),
        ("due_ms", [.int 0]), ("note", [.text ""])]), ("placed", [("answer", [.text "1"])])])
      (isQuery := fun q => (storeQueries config q).isSome) with rows_max, work_max }

/-- `lake exe check find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [{ name := "every transaction keeps every job under its order's key", bounds := { rows_max := some 2, work_max := 600000 }
     run := fun b => found (b.rows_max.getD 2) b.work_max },
   runsSearch.toSearch "adding runs keeps every job under its order's key"]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let checked := check
  Lanes.Testing.report args ([Lanes.Testing.Result.check
    "payments: no order charged twice, and an order paid has a payment that succeeded"
    checked checked.renderSystem]
    ++ searches.map (·.result) ++ Lanes.Testing.Result.tests (webTests
      ++ [("payments: the migrations make the declared tables", migrationsDeclared)] ++ (← live)))
