import Lanes
import Lanes.Check
import Lanes.Testing
import Proofs.Service
import Tests.Fakes.Stripe

/-! The shop in `Check.Service.model`: requests through its router, two charge workers and the payment service, with crashes and calls not answered. -/

namespace Shop.ServiceTests

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check Shop Shop.Testing.Stripe

def config : Shop.Config :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

def settings : Web.Settings := { webhookSecret := ⟨"whsec_test"⟩ }

/-- What a customer or Stripe asks of the shop over HTTP. -/
inductive Ask where
  | place (key : String) (order amount : Int64)
  | hook (w : Webhook)
  deriving DecidableEq, Hashable, Repr

def Ask.request : Ask → Http.Request
  | .place key order amount =>
    { method := .post, path := ["orders"]
      headers := [("idempotency-key", key), ("content-type", "application/x-www-form-urlencoded")]
      body := (Http.encodeForm [("order", toString order.toInt), ("amount", toString amount.toInt)]).toUTF8 }
  | .hook w =>
    { webhook settings.webhookSecret 1000 ["stripe", "webhook"]
        ((eventBody 0 ⟨w.id, w.state, config.create w.params⟩).getD .empty) with
      arrived_ms := 1000 * 1000 }

/-- The task of a request: what `Web.router` decides, answered with the response's status. -/
def front (ask : Ask) : Program ShopDb ShopError (Lease.Call Charge) Stripe.Answer Nat :=
  route config settings (·.status) ask.request

abbrev Start := Ask ⊕ Lease.Of Charge
abbrev Result := Nat ⊕ Lease.Result Charge

instance : DecidableEq Start := inferInstance
instance : DecidableEq Result := inferInstance
instance : DecidableEq Held := inferInstance

abbrev St := Service.State Start ShopDb Stripe.Answer Result Held

instance : DecidableEq St := Service.instDecidableEqState
instance : BEq St := instBEqOfDecidableEq

/-- What the outside may say and which faults a check has. -/
structure Faults where
  name : String
  service : Service.Faults := {}
  refusals : List Stripe.Answer := []
  statuses : List Payments.Status := [.succeeded]
  places : List Ask := [.place "k" 0 5]

def fresh (d : Held) : IntentId := s!"pi_{d.inner.inner.things.length + 7}"

def app (f : Faults) :=
  service config front 2 (fun d _ => .made (fresh d) .processing :: f.refusals) f.places
    (fun d =>
      (d.inner.inner.things.flatMap fun t =>
        f.statuses.map fun st => (⟨t.id, st, t.params⟩, [.hook ⟨t.id, st, t.params⟩]))
      ++ d.inner.inner.unseen.map fun (_, p) =>
        (⟨fresh d, .succeeded, p⟩, [.hook ⟨fresh d, .succeeded, p⟩]))
    f.service (tasks_max := 8)

def orders (s : St) : List Order := s.db.orders.entries.map (·.2)
def jobs (s : St) : List (Job Charge) := Lease.jobs charges ShopDb.chargesRef s.db
def things (s : St) := s.outside.inner.inner.things
def view (s : St) : Lease.View Charge (Payments.Answer IntentId) :=
  Lease.World.view charges ShopDb.chargesRef s

def paid (s : St) (order : Int64 := 0) : Bool :=
  (orders s).any fun o => o.id == order && o.status == Status.paid

def claims : List (Check.Property St) :=
  Lease.invariants view ++
  [ .always "no order is charged twice" fun s =>
      (orders s).all fun o => (s.outside.slots.filter (·.request.order == o.id)).length ≤ 1,
    .always "every order has its charge job" fun s =>
      (orders s).all fun o => (jobs s).any fun j => j.id == o.id && j.work.order == o.id,
    .always "an order paid has a payment that succeeded" fun s =>
      (orders s).all fun o => o.status != Status.paid || (things s).any fun t =>
        t.params.order == o.id && t.state == .succeeded ]

def witnesses (f : Faults) : List (Check.Property St) :=
  [ .sometimes "an order is paid" (paid ·),
    .sometimes "the charge is done, and its key saved on the order" fun s =>
      (jobs s).any (·.status == .done) && (orders s).any (·.stripeChargeId.isSome) ]
  ++ (if f.service.crashes > 0 || f.service.callUnknowns > 0 then
    [.sometimes "a second attempt calls under the first one's key, and no second payment is made"
      fun s => s.nextCall == 2 && s.outside.slots.length == 1 && (things s).length == 1]
  else [])
  ++ (if f.service.storeUnknowns > 0 then
    [.sometimes "a call to the store is not answered, and commits late" fun s =>
      s.faults.storeUnknowns == 0 && s.lost.isEmpty && paid s]
  else [])
  ++ (if f.refusals.isEmpty then [] else
    [.sometimes "a charge is failed by a rejection" fun s =>
      (jobs s).any fun j => j.status == .failed && j.note == "401 "])
  ++ (if f.places.length > 1 then
    [.sometimes "an order placed twice under its key is answered placed twice, with one charge job"
      fun s => (s.results.filter (·.2 == .inl 200)).length == 2 && (jobs s).length == 1]
  else [])

def check (f : Faults) :=
  Check.search (Service.model (app f)) (claims ++ witnesses f) {} Service.Label.kind

def crashing : Faults :=
  { name := "with a crash and an attempt not answered", service := { crashes := 1, callUnknowns := 1 } }

def storeLosing : Faults :=
  { name := "with a call to the store not answered", service := { storeUnknowns := 1 } }

def refusing : Faults := { name := "with a rejection", refusals := [.rejected 401 ""] }

def placedTwice : Faults :=
  { name := "with the order placed twice", places := [.place "k" 0 5, .place "k" 0 5] }

def small : List Faults := [crashing, storeLosing, refusing]

def large : List Faults :=
  [ { name := "with a crash, a rejection, and calls to the store and an attempt failed and not answered"
      service := { crashes := 1, storeFails := 1, storeUnknowns := 1, callUnknowns := 1 }
      refusals := [.rejected 401 ""] },
    placedTwice ]

def results (fs : List Faults := small) : List Lanes.Testing.Result :=
  fs.map fun f =>
    let report := check f
    .check s!"payments in the service model: no order is charged twice by two charge workers, {f.name}"
      report (report.renderModel (fun _ => "") reprStr)

/-- Simulated runs of two orders with every fault at once. -/
def dst (runs : Nat) : Lanes.Testing.Result :=
  let f : Faults :=
    { name := "two orders, crashes, rejections, and calls failed and not answered"
      service := { crashes := 2, storeFails := 2, storeUnknowns := 2, callUnknowns := 2 }
      refusals := [.rejected 401 "", .rejected 429 ""]
      statuses := [.succeeded, .requiresPaymentMethod]
      places := [.place "k" 0 5, .place "l" 1 7] }
  let report := Check.dstWithRole (Service.model (app f)) (claims ++ [.sometimes "an order is paid" (paid ·)])
    Service.Label.role { runs, maxSteps := 120, firstSeed := 0, swarm := true }
  .ofBool .check s!"payments (simulated): {f.name}" (report.failure.isNone && report.unreached.isEmpty)
    (if report.failure.isNone then s!"unreached: {report.unreached}" else "a property failed")

/-- The theorem `Shop.charged_at_most_once` is of these runs: the requests are tasks of the
router's. -/
example (f : Faults) :
    (Service.model (app f)).toSpec.Invariant fun s =>
      ∀ order, (s.outside.slots.filter (·.request.order == order)).length ≤ 1 :=
  charged_at_most_once config front (fun ask => route_front config settings _ ask.request)
    _ _ _ _ _ _ _ _

end Shop.ServiceTests
