import Lanes.Check
import Shop.Model.Stripe
import Shop.Web

/-! The shop as `Check.Service.model` runs it: charge workers beside its requests and the payment
service, its states and the properties its model check searches. The proofs and the tests both
import it; `Main` does not. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- What the payment service holds: the payments made under each key, and their statuses. -/
abbrev Held := Outside.Resource.ComposedState Jobs.Run Stripe.IntentId Stripe.Status Charge
/-- An event the payment service sends: a payment that entered a status. -/
abbrev Event := Outside.Resource.Event Stripe.IntentId Stripe.Status Charge

/-- The payment service behind idempotency keys, its answers read as the shop reads Stripe's. -/
def stripe (maxDeliveries : Nat := 1) :
    Lanes.Model.Rpc.Server Held (Outside.Idempotent.Keyed Jobs.Run Charge) Stripe.Answer Event :=
  (Outside.Resource.keyedServer Stripe.lifecycle maxDeliveries).read Stripe.Answer.modelled

/-- The shop as `Check.Service.model` runs it: `workers` charge workers (`Shop.chargeWorker`, the
worker of `Shop.writes`) beside the shop's own tasks `front` and the payment service. -/
def service {F R : Type} (config : Config)
    (front : F → Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R) (workers : Nat)
    (answers : Held → Nat → List Stripe.Answer) (todo : List F := [])
    (events : Held → List (Event × List F) := fun _ => []) (faults : Service.Faults := {})
    (maxDeliveries : Nat := 1) (idleRounds : Bool := false)
    (tasks_max : Nat := todo.length + workers * (config.jobs.batch_max + 1)) :
    Service.Setup (F ⊕ Lease.Of Charge) ShopDb ShopError (Lease.Call Charge) Stripe.Answer
      (R ⊕ Lease.Result Charge) Held Event :=
  Lease.beside (chargeWorker config).queue front workers (chargeWorker config).lease
    (chargeWorker config).onEnd ShopDb.empty (stripe maxDeliveries) answers todo events faults
    idleRounds tasks_max (chargeWorker config).onAnswer

/-- The shop's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes :
    Service.Routes ShopDb ShopError Cmd (Lease.Call Charge) Stripe.Answer where
  cmd c := cmdHandler.run c

/-- A request to the shop as a task: the router's own decision. -/
def route {R : Type} (config : Config) (observe : Http.Response → R)
    (request : Http.Request) : Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R :=
  routes.decide (Web.router config) observe request

/-- A state of `service`'s runs, its own tasks of type `F` answered with `R`. -/
abbrev State (F R : Type) :=
  Service.State (F ⊕ Lease.Of Charge) ShopDb Stripe.Answer (R ⊕ Lease.Result Charge) Held

namespace State

variable {F R : Type}

/-- The orders stored. -/
def orders (s : State F R) : List Order := s.db.orders.entries.map (·.2)

/-- The jobs of the outbox of charges. -/
def jobs (s : State F R) : List (Jobs.Job Charge) := Lease.jobs charges s.db

/-- The payments the service made. -/
def resources (s : State F R) := s.outside.inner.inner.resources

/-- The state as the lease's invariants read it. -/
def view (s : State F R) : Lease.View Charge (Stripe.ModelAnswer Stripe.IntentId) :=
  Lease.World.view charges s

/-- Whether `order` is paid. -/
def paid (s : State F R) (order : OrderId := ⟨0, by decide⟩) : Bool :=
  (orders s).any fun o => o.id == order && o.status == Status.paid

end State

/-- What the model check finds in every state: the lease's invariants, no order charged twice,
every order with its charge job, and an order paid only by a payment that succeeded. -/
def properties {F R : Type} : List (Check.Property (State F R)) :=
  Lease.invariants State.view ++
  [ .always "no order is charged twice" fun s =>
      (State.orders s).all fun o => (s.outside.slots.filter (·.request.order == o.id)).length ≤ 1,
    .always "every order has its charge job" fun s =>
      (State.orders s).all fun o => (State.jobs s).any fun j => j.id == o.id.val && j.work.order == o.id,
    .always "an order paid has a payment that succeeded" fun s =>
      (State.orders s).all fun o => o.status != Status.paid || (State.resources s).any fun t =>
        t.params.order == o.id && t.state == .succeeded ]

end Shop
