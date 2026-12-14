import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`shop [--memory] [port]`. Orders, idempotency keys, and the outbox of charges are kept in
PostgreSQL, connected as `DATABASE_URL` or libpq's variables say (`PGHOST`, `PGPORT`, `PGUSER`,
`PGPASSWORD`, `PGDATABASE`); with `DATABASE_URL=sqlite:PATH` in SQLite, and with `--memory` in the
store in memory, lost when it stops. Migrated via `Shop.migrations`: at startup pending migrations
run, and it refuses to start on any table differing from `ShopDb.schema`. Each charge is a PaymentIntent
made at Stripe with the account's secret key (`STRIPE_SECRET_KEY`), and an order is paid when
Stripe's webhook, signed with the endpoint's secret (`STRIPE_WEBHOOK_SECRET`), says so.
-/

open Lanes Shop

structure Setup where
  env : App.EnvConfig
  stripe : Stripe.Account
  webhookSecret : Secret
  name : Stripe.Name
  currency : String
  method : String
  customer : Option String

open Environment in
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let key ← secret "STRIPE_SECRET_KEY"
    (doc := "The Stripe account's secret key, sk_test_… or sk_live_….")
  let webhookSecret ← secret "STRIPE_WEBHOOK_SECRET"
    (doc := "The secret of the webhook's endpoint at Stripe, whsec_…, for POST /stripe/webhook.")
  let url : Environment.Var :=
    { name := "STRIPE_URL", doc := "Stripe's origin: override only for tests."
      default := some "https://api.stripe.com" }
  let at_ ← field url fun url =>
    (Http.Client.Call.at url { method := .post, path := Stripe.path }).elim
      (.error "not an origin, https://host[:port]") .ok
  let named : Environment.Var :=
    { name := "STRIPE_NAME", default := some appName.val
      doc := "What the shop is called at the account: before a charge's id in its idempotency \
        key and in its payments' metadata. One for each database that charges the account." }
  let name ← field named fun name =>
    (Stripe.Name.of? name).elim (.error "at most 200 characters, none a colon") .ok
  let currency ← get "SHOP_CURRENCY" "usd" (doc := "The currency of every order, as Stripe names it.")
  let method ← get "SHOP_PAYMENT_METHOD" "pm_card_visa"
    (doc := "The payment method every order is charged to: a test method, or one saved to \
      SHOP_CUSTOMER.")
  let customer ← opt "SHOP_CUSTOMER" (doc := "The customer the payment method is saved to.")
  let stripe : Stripe.Account := match at_ with
    | some c => { secret := key, host := c.host, port := c.port, scheme := c.scheme }
    | none => { secret := key }
  return { env, stripe, webhookSecret, name := name.getD appName, currency, method, customer }

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup appName.val args
  let config : Config :=
    { name := s.name, currency := s.currency, method := s.method, customer := s.customer }
  let cfg := Serve.appConfig config s.stripe { webhookSecret := s.webhookSecret }
    (stores := [Postgres.App.store, Sqlite.App.store]) (env := some s.env)
  Serve.run cfg args
