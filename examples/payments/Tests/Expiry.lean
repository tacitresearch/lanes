import Lanes
import Lanes.Check
import Lanes.Testing
import Shop.Model.Expiry
import Tests.Setup

/-! The charge worker's send decision beside a Stripe whose keys expire, at and one past the bound on the clocks' skew. -/

namespace Shop.ExpiryTests

open Lanes Lanes.Db Lanes.Check Shop Shop.Expiry

/-- The shop's configuration, with its key's time at the default, twelve hours. -/
def config : Shop.Config := Tests.config

/-- An hour, in milliseconds. -/
def hour : Nat := 3600 * 1000

/-- The greatest skew `Shop.Expiry.charged_at_most_once` takes with `config`: six hours. -/
def skew_max : Nat := (Stripe.keyLifetime_ms - config.key_ms) / 2

/-- The times Stripe's clock moves through: around the key's time by the shop's clock under
either skew, and around the key's lifetime at Stripe. -/
def times : List Nat :=
  [6 * hour, 12 * hour, 18 * hour - 1, 18 * hour, 18 * hour + 1, 24 * hour - 1, 24 * hour,
    24 * hour + 1, 30 * hour, 36 * hour]

/-- What the shop's clock may read at `now_ms`: Stripe's time, or as far from it as `skew`. -/
def readings (skew now_ms : Nat) : List Nat := [now_ms - skew, now_ms, now_ms + skew].eraseDups

/-- The steps offered in `s`: the clock moved to each of `times`, each of `orders` placed and its
charge attempted at each reading of the shop's clock, and each key forgotten. -/
def offer (skew : Nat) (orders : List OrderId) (s : World) : List Step :=
  times.map .tick
    ++ orders.flatMap (fun order => (readings skew s.now_ms).map fun r => .place ⟨order, ⟨5, by decide⟩, Int64.ofNat r⟩)
    ++ s.placed.flatMap (fun c => (readings skew s.now_ms).map fun r => .attempt c r)
    ++ s.keys.map (.forget ·.key)

/-- An attempt that is always sent: the worker without its guard. -/
def unguarded (call : Lease.Call Charge) (_ : Nat) : Send :=
  .send (call.run.key config.name.toKeyName) (config.create call.work)

/-- Whether some order was charged twice. -/
def twice (s : World) : Bool := s.placed.any fun c => (payments s c.order).length ≥ 2

/-- What the worker's guard keeps, and what some run reaches. -/
def claims : List (Check.Property World) :=
  [ .always "no order is charged twice" fun s => !twice s,
    .sometimes "an order is charged" fun s => s.keys.length ≥ 1,
    .sometimes "Stripe forgets a key, and its order is still charged once" fun s =>
      s.keys.any (!·.kept) && !twice s,
    .sometimes "an attempt past its key's time is given up" fun s => !s.unsent.isEmpty,
    .sometimes "an order is charged while the shop's clock reads past Stripe's" fun s =>
      s.keys.any fun k => k.at_ms < k.work.placed_ms.toNatClampNeg ]

/-- The exhaustive search of `orders` placed and charged by `send` with the clocks `skew` apart. -/
def check (send : Lease.Call Charge → Nat → Send) (skew : Nat) (orders : List OrderId)
    (props : List (Check.Property World)) :=
  Check.search (machine send skew (offer skew orders)) props { states_max := 2_000_000 }
    fun
      | .tick _ => "tick"
      | .place _ => "place"
      | .attempt .. => "attempt"
      | .forget _ => "forget"

/-- The searches: the guard keeps each order to one payment at the bound on the skew, and does
not one past it; without the guard an order is charged twice. -/
def results : IO (List Lanes.Testing.Result) := do
  let render (r : Check.Report World Step) := r.render reprStr reprStr
  let safe := check config.send skew_max [⟨0, by decide⟩, ⟨1, by decide⟩] claims
  let skewed := check config.send (skew_max + 1) [⟨0, by decide⟩]
    [.sometimes "an order is charged twice" twice]
  let bare := check unguarded 0 [⟨0, by decide⟩] [.sometimes "an order is charged twice" twice]
  return [ .check "payments beside a Stripe whose keys expire: no order is charged twice with the clocks six hours apart"
      safe (render safe),
    .check "payments beside a Stripe whose keys expire: with the clocks a millisecond further apart an order is charged twice"
      skewed (render skewed),
    .check "payments beside a Stripe whose keys expire: without the worker's guard an order is charged twice"
      bare (render bare) ]

end Shop.ExpiryTests
