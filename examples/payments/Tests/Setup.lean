import Shop.Web

/-! What the shop's tests share: the configuration they run it with, its webhook's settings, and a request to place an order. -/

namespace Shop.Tests

open Lanes Lanes.Http Shop

/-- The configuration the tests run the shop with: one charge a round, which keeps the states of
the service model few, and two attempts under a short lease, which keep a run short. -/
def config : Shop.Config :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

def settings : Web.Settings := { webhookSecret := ⟨"whsec_test"⟩ }

/-- `POST /orders` (`Web.Routes.placeOrder`) of `order` for `amount`, under `key` if there is one.
The numbers are not checked, so a test can send what the route refuses. -/
def placeRequest (key : Option String) (order amount : Int64) : Request :=
  { method := Web.Routes.placeOrder.method, path := Web.Routes.placeOrder.path.print ()
    headers := ("content-type", "application/json") :: (key.map ("idempotency-key", ·)).toList
    body := (Json.mkObj [("order", toJson order), ("amount", toJson amount)]).compress.toUTF8 }

/-- `GET /orders/<order>` (`Web.Routes.orderStatus`). The id is not checked, so a test can name
one the route refuses: `Path.int64` prints it as the route's capture reads it. -/
def statusRequest (order : Int64) : Request :=
  { method := Web.Routes.orderStatus.method, path := ("orders" /> Path.int64).print order }

end Shop.Tests
