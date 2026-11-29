import Shop.Serve

/-!
`shop [port]`. Orders and the outbox of their charges are kept in PostgreSQL, connected as
libpq's variables say (`PGHOST`, `PGPORT`, `PGUSER`, `PGPASSWORD`, `PGDATABASE`), in the tables
`migrations/` makes: at the start the migrations not yet run are run, and it refuses to start on
other tables. Each charge is a PaymentIntent made at Stripe with the account's secret key
(`STRIPE_SECRET_KEY`), and an order is paid when Stripe's webhook, signed with the endpoint's
secret (`STRIPE_WEBHOOK_SECRET`), says so. `setup` reads the environment once, at the start,
and the process refuses to start with a list of every variable that is not valid.
-/

open Lanes Shop

structure Setup where
  host : String
  stripe : Stripe.Account
  webhookSecret : Secret
  keyPrefix : String
  currency : String
  method : Option String
  migrations : String

open Environment in
def setup : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let key ← secret "STRIPE_SECRET_KEY"
    (doc := "The Stripe account's secret key, sk_test_… or sk_live_….")
  let webhookSecret ← secret "STRIPE_WEBHOOK_SECRET"
    (doc := "The secret of the webhook's endpoint at Stripe, whsec_…, for POST /stripe/webhook.")
  let url : Environment.Var :=
    { name := "STRIPE_URL", doc := "Stripe's origin: another only for a test, as stripe-mock's."
      default := some "https://api.stripe.com" }
  let at_ ← field url fun url =>
    (Http.Client.Call.at url { method := .post, path := Stripe.path }).elim
      (.error "not an origin, https://host[:port]") .ok
  let keyPrefix ← get "STRIPE_KEY_PREFIX" "shop-"
    (doc := "What comes before a charge's id in its idempotency key: one for each database \
      that charges the account.")
  let currency ← get "SHOP_CURRENCY" "usd" (doc := "The currency of every order, as Stripe names it.")
  let method ← opt "SHOP_PAYMENT_METHOD"
    (doc := "The payment method every charge is confirmed with at once, as pm_card_visa in \
      test mode. Unset, the customer's browser confirms.")
  let migrations ← get "LANES_MIGRATIONS" "migrations"
    (doc := "The directory of the .sql files each run once, in the order of their names, at the start.")
  let stripe : Stripe.Account := match at_ with
    | some c => { secret := key, host := c.host, port := c.port, scheme := c.scheme }
    | none => { secret := key }
  return { host, stripe, webhookSecret, keyPrefix, currency, method, migrations }

def main (args : List String) : IO UInt32 := do
  let port := (args.head? >>= String.toNat?).getD 8080
  let s ← Environment.load setup "shop"
  let d : Serve.Deployment :=
    { config := { currency := s.currency, method := s.method }
      web := { webhookSecret := s.webhookSecret }, stripe := s.stripe, keyPrefix := s.keyPrefix
      server := { host := s.host, port := port.toUInt16 }
      postgres := ← Postgres.Client.fromEnv
      migrations := ← Postgres.Typed.readMigrations s.migrations }
  match ← (Serve.start d).block with
  | .error problems =>
    IO.eprintln "shop: not started: the database is not ready, or not as declared:"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  | .ok running =>
    IO.println s!"shop listening on http://{s.host}:{running.port.getD 0}"
    (← IO.getStdout).flush
    Lanes.block (running.stopOnSignal 10000)
    return 0
