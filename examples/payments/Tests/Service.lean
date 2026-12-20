import Lanes
import Lanes.Check
import Lanes.Testing
import Shop.Model.Service
import Tests.Fakes.Stripe
import Tests.Setup

/-! The shop in `Check.Service.model`: requests through its router, two charge workers and the payment service, with crashes and calls not answered. -/

namespace Shop.ServiceTests

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check Shop Shop.Tests Shop.Testing.Stripe

/-- What a customer or Stripe asks of the shop over HTTP. -/
inductive Ask where
  | place (key : String) (order : OrderId) (amount : Amount)
  | hook (w : Webhook)
  deriving DecidableEq, Hashable, Repr

/-- The request of an ask: an order placed under its key, or Stripe's webhook, signed. -/
def Ask.request : Ask → Http.Request
  | .place key order amount => placeRequest key (toJson (Web.PlaceOrderBody.mk order amount)).compress
  | .hook w => Tests.hook ⟨w.intent, w.status, config.create w.charge⟩

/-- The task of a request: what `Web.router` decides, answered with the response's status. -/
def front (ask : Ask) : Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer Nat :=
  route config (·.status) ask.request

abbrev Start := Ask ⊕ Lease.Of Charge
abbrev Result := Nat ⊕ Lease.Result Charge

private def taskName : Start → String
  | .inl (.place ..) => "place"
  | .inl (.hook _) => "webhook"
  | .inr _ => "charge worker"

instance : DecidableEq Start := inferInstance
instance : DecidableEq Result := inferInstance
instance : DecidableEq Held := inferInstance

abbrev St := Shop.State Ask Nat

/-- A check's scenario: what the outside may say, the orders placed, and the faults. -/
structure Scenario where
  name : String
  service : Service.Faults := {}
  refusals : List Stripe.Answer := []
  statuses : List Stripe.Status := [.succeeded]
  places : List Ask := [.place "k" ⟨0, by decide⟩ ⟨5, by decide⟩]
  states_max : Nat := 1_000_000

/-- The id of the next payment the service makes. -/
def fresh (d : Held) : Stripe.IntentId := s!"pi_{d.inner.inner.resources.length + 7}"

/-- The shop with two charge workers in scenario `f`. -/
def app (f : Scenario) :=
  service config front {
    workers := 2, todo := f.places, faults := f.service, tasks_max := some 8
    answers := fun d _ => .made (fresh d) .processing :: f.refusals
    events := fun d =>
      (d.inner.inner.resources.flatMap fun t =>
        f.statuses.map fun st => (⟨t.id, st, t.params⟩, [.hook ⟨t.id, st, t.params⟩]))
      ++ d.inner.inner.unseen.map fun (_, p) =>
        (⟨fresh d, .succeeded, p⟩, [.hook ⟨fresh d, .succeeded, p⟩]) }

/-- What some run reaches, in scenario `f`. -/
def witnesses (f : Scenario) : List (Check.Property St) :=
  [ .sometimes "an order is paid" (State.paid ·),
    .sometimes "the charge is done, and its payment saved on the order" fun s =>
      (State.jobs s).any (·.status == .done) && (State.orders s).any (·.stripeChargeId.isSome) ]
  ++ (if f.service.crashes > 0 || f.service.callUnknowns > 0 then
    [.sometimes "a second attempt calls under the first one's key, and no second payment is made"
      fun s => s.nextCall == 2 && s.outside.slots.length == 1 && (State.resources s).length == 1]
  else [])
  ++ (if f.service.storeUnknowns > 0 then
    [.sometimes "a call to the store is not answered, and commits late" fun s =>
      s.faults.storeUnknowns == 0 && s.lost.isEmpty && State.paid s]
  else [])
  ++ (if f.refusals.isEmpty then [] else
    [.sometimes "a charge is failed by a rejection" fun s =>
      (State.jobs s).any fun j => j.status == .failed && j.note == "401"])
  ++ (if f.places.length > 1 then
    [.sometimes "an order placed twice under its key is answered placed twice, with one charge job"
      fun s => (s.results.filter (·.2 == .inl 200)).length == 2 && (State.jobs s).length == 1]
  else [])

/-- The exhaustive search of scenario `f`. -/
def check (f : Scenario) :=
  Check.search (Service.model (app f)) (properties ++ witnesses f) { states_max := f.states_max } Service.Label.kind

/-- A crash, and an attempt not answered. -/
def crashing : Scenario :=
  { name := "with a crash and an attempt not answered", service := { crashes := 1, callUnknowns := 1 } }

/-- A call to the store not answered. -/
def storeLosing : Scenario :=
  { name := "with a call to the store not answered", service := { storeUnknowns := 1 } }

/-- A charge Stripe rejects. -/
def refusing : Scenario := { name := "with a rejection", refusals := [.rejected 401 none] }

/-- The order placed twice under its key. -/
def placedTwice : Scenario :=
  { name := "with the order placed twice", states_max := 8_000_000
    places := [.place "k" ⟨0, by decide⟩ ⟨5, by decide⟩, .place "k" ⟨0, by decide⟩ ⟨5, by decide⟩] }

/-- The scenarios `lake test` searches. -/
def small : List Scenario := [crashing, storeLosing, refusing]

/-- The scenarios `lake test -- --large` searches too. The five fault dimensions are split across
three exhaustive scenarios (each under two million states) while `dst` combines all of them across
two orders. -/
def large : List Scenario :=
  [ { name := "with a crash, a rejection, and an attempt not answered"
      service := { crashes := 1, callUnknowns := 1 }
      refusals := [.rejected 401 none]
      states_max := 2_000_000 },
    { name := "with a crash, a rejection, and a call to the store failed"
      service := { crashes := 1, storeFails := 1 }
      refusals := [.rejected 401 none]
      states_max := 2_000_000 },
    { name := "with a call to the store and an attempt not answered"
      service := { storeUnknowns := 1, callUnknowns := 1 }
      states_max := 2_000_000 },
    placedTwice ]

/-- The searches of `fs`, as test results. -/
def results (fs : List Scenario := small) : IO (List Lanes.Testing.Result) :=
  fs.mapM fun f => do
    let report := check f
    return .check s!"payments in the service model: no order is charged twice by two charge workers, {f.name}"
      report (report.render Service.State.summary (Service.Label.describe taskName))

/-- Simulated runs of two orders with every fault at once. -/
def dst (runs : Nat) : IO Lanes.Testing.Result := do
  let f : Scenario :=
    { name := "two orders, crashes, rejections, and calls failed and not answered"
      service := { crashes := 2, storeFails := 2, storeUnknowns := 2, callUnknowns := 2 }
      refusals := [.rejected 401 none, .rejected 429 none]
      statuses := [.succeeded, .requiresPaymentMethod]
      places := [.place "k" ⟨0, by decide⟩ ⟨5, by decide⟩, .place "l" ⟨1, by decide⟩ ⟨7, by decide⟩] }
  let report := Check.dstWithRole (Service.model (app f)) (properties ++ [.sometimes "an order is paid" (State.paid ·)])
    Service.Label.role { runs, maxSteps := 120, firstSeed := 0, swarm := true }
  return .dst s!"payments (simulated): {f.name}" report (report.render Service.State.summary (Service.Label.describe taskName))

end Shop.ServiceTests
