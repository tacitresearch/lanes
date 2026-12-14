import Lanes.Check
import Shop.Model.Stripe
import Shop.Web

/-! The shop as `Check.Service.model` runs it: charge workers beside its requests and the payment
service. The proofs and the tests both import it; `Main` does not. -/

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

end Shop
