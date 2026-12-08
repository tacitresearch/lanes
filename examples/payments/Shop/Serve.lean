import Shop.Web

/-! Everything the shop writes with (`spec`), and how its charge worker asks Stripe. This file only performs. -/

namespace Shop.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

/-- Makes the payment `c` under `key`: what Stripe answered, or why there is no answer, and the
payment may have been made. -/
def stripeExchange (a : Stripe.Account) (key : String) (c : Stripe.Create)
    (config : Client.Config := {}) : Async (Except Client.Failure Stripe.Answer) := do
  return (← Client.exchange (Stripe.call a key c) config).map Stripe.interpret

/-- An attempt of a charge: sends the payment under the run's idempotency key while the key is
within `key_ms` of when the order was placed, and answers a rejection once it is not. -/
def stripePerform (config : Config) (a : Stripe.Account) (http : Client.Config := {}) :
    Db.Lease.Call Charge → Nat → Async (Rpc.Reply Stripe.Answer) :=
  fun call deadline_ms => do
    let now ← Std.Time.Timestamp.now
    if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg
        now.toMillisecondsSinceUnixEpoch.toInt.toNat then
      let answer ← stripeExchange a (Stripe.jobKey config.name call.run) (config.create call.work)
        { http with timeout_ms := min http.timeout_ms deadline_ms }
      return match answer with
        | .ok answer => .answer answer
        | .error .unwritable | .error (.noAddress _) | .error (.connect _)
        | .error (.proxyRejected _) | .error (.proxyFailed _) | .error (.tls _) | .error .timedOut
        | .error .incomplete | .error (.broken _) | .error .poolFull | .error .poolClosed
        | .error .noConnection => .unknown
    else
      return .answer (.rejected 400 "idempotency_key_expired")

/-- What the pruner deletes: placed keys past their time. A charge row is never pruned, since
every order keeps its charge (`Charged`). -/
def pruneTasks (config : Config) : List (Db.PruneTask ShopDb ShopError) :=
  [Db.PruneTask.keys Shop.placed (name := "prune.placed") (retention_ms := config.key_ms)]

/-- Everything the shop writes with: its router's commands, its charge worker, whose attempts
make payments at Stripe, and the tasks of its pruner. -/
def spec (config : Config) (stripe : Stripe.Account) (http : Client.Config := {})
    (poll_ms : Nat := 1000) : App.Spec ShopDb ShopError ShopCmd where
  handler := cmdHandler
  workers := [{ W := Charge, A := Stripe.Answer, queue := charges, lease := config.lease
                onEnd := onChargeFinished config, call := stripePerform config stripe http, poll_ms }]
  prunes := pruneTasks config

end Shop.Serve
