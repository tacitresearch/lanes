import Lanes.Check
import Lanes.Outside.Idempotent
import Shop.Jobs

/-!
The charge worker's send decision (`Shop.Config.send`) beside a Stripe whose idempotency keys
expire, with time. Instantiates `Lanes.Outside.Idempotent.Timed` with Stripe's key lifetime
(`Stripe.keyLifetime_ms`), order ids, and charge placement stamps.
-/

namespace Shop.Expiry

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check Lanes.Outside.Idempotent

abbrev Key := Timed.Key String Charge
abbrev World := Timed.World String Charge OrderId
abbrev Step := Timed.Step String Charge

/-- Whether a reading of the shop's clock is within `skew` of Stripe's. -/
abbrev near := Timed.near

/-- The call of an attempt of a charge: under run 0 of the job of its order's id. -/
def call (c : Charge) : Lease.Call Charge := ⟨⟨c.order.val, 0⟩, c⟩

/-- Timing and identity parameters of the shop beside Stripe with clock skew `skew`. -/
def params (skew : Nat) : Timed.Params Charge OrderId where
  id c := c.order
  placed_ms c := c.placed_ms.toNatClampNeg
  keyLifetime_ms := Stripe.keyLifetime_ms
  skew := skew

/-- Adapt `Config.send` (which returns `Send`) to `Timed`'s `Option String` decision. -/
def sendFn (send : Lease.Call Charge → Nat → Send) (c : Charge) (read_ms : Nat) : Option String :=
  match send (call c) read_ms with
  | .send key _ => some key
  | .giveUp _ => none

/-- The state after a step, or none where it may not be taken. `send` is the worker's decision
(`Config.send`). -/
def step (send : Lease.Call Charge → Nat → Send) (skew : Nat) (s : World) : Step → Option World :=
  Timed.step (params skew) (sendFn send) s

/-- The shop's attempts beside Stripe, taking of the steps `offer` names those that may be
taken. -/
def machine (send : Lease.Call Charge → Nat → Send) (skew : Nat) (offer : World → List Step) :
    Machine World Step where
  init := [{}]
  next := Timed.next (params skew) (sendFn send) offer

/-- The payments Stripe made for `order`. -/
def payments (s : World) (order : OrderId) : List Key :=
  Timed.effects (·.order) s order

end Shop.Expiry
