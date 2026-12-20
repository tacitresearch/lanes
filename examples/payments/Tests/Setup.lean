import Shop.Web
import Tests.Fakes.Stripe

/-! What the shop's tests share: the configuration they run it with, and its requests, made from
its typed routes. -/

namespace Shop.Tests

open Lanes Lanes.Http Shop Shop.Testing.Stripe

/-- The configuration the tests run the shop with: one charge a round, which keeps the states of
the service model few, and two attempts under a short lease, which keep a run short. -/
def config : Shop.Config :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, method := "pm_card_visa", webhookSecret := ⟨"whsec_test"⟩ }

/-- `POST /orders` (`Web.Routes.placeOrder`) with the JSON `body`, under `key` if there is one:
a body of any text, so that a test can send what the route refuses. -/
def placeRequest (key : Option String) (body : String) : Request :=
  Web.Routes.placeOrder.request () ()
    (("content-type", "application/json") :: (key.map ("idempotency-key", ·)).toList) body.toUTF8

/-- The JSON body of an order of `order` for `amount`, as `Web.PlaceOrderBody` writes it. -/
def orderBody (order amount : Int64) (horder : 0 ≤ order := by decide)
    (hamount : 0 < amount := by decide) : String :=
  (toJson (Web.PlaceOrderBody.mk ⟨order, horder⟩ ⟨amount, hamount⟩)).compress

/-- `POST /orders` of `order` for `amount` under `key`. -/
def place (key : String) (order amount : Int64) (horder : 0 ≤ order := by decide)
    (hamount : 0 < amount := by decide) : Request :=
  placeRequest key (orderBody order amount horder hamount)

/-- A request for a valid id, using the same capture as the handler. -/
def statusRequest (order : Int64) (h : 0 ≤ order := by decide) : Request :=
  Web.Routes.orderStatus.request ⟨order, h⟩ ()

/-- This deliberately invalid capture cannot be built from an `OrderId`. -/
def negativeStatus : Request :=
  { method := Web.Routes.orderStatus.method, path := ("orders" /> Path.int64).print (-1) }

/-- Stripe's webhook about `i`, signed with `secret` at `t` (seconds), arriving at `arrived_s`. -/
def hook (i : Intent) (arrived_s : Nat := 1000) (t : Nat := 1000)
    (secret : Secret := config.webhookSecret) : Request :=
  let body := (eventBody 0 i).getD .empty
  { Web.Routes.stripeWebhook.request () () (signed secret t body) body with
    arrived_ms := arrived_s * 1000 }

end Shop.Tests
