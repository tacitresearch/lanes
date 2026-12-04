import Shop.Serve
import Lanes.Services.Postgres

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
  name : Stripe.Name
  currency : String
  method : String
  customer : Option String
  migrations : String

open Environment in
def setup : Environment.Reader Setup := do
  let host ← get "LANES_HOST" "127.0.0.1" (doc := "The address to listen on.")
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
    { name := "STRIPE_NAME", default := some "shop"
      doc := "What the shop is called at the account: before a charge's id in its idempotency \
        key and in its payments' metadata. One for each database that charges the account." }
  let name ← field named fun name =>
    (Stripe.Name.of? name).elim (.error "at most 200 characters, none a colon") .ok
  let currency ← get "SHOP_CURRENCY" "usd" (doc := "The currency of every order, as Stripe names it.")
  let method ← get "SHOP_PAYMENT_METHOD" "pm_card_visa"
    (doc := "The payment method every order is charged to: a test method, or one saved to \
      SHOP_CUSTOMER.")
  let customer ← opt "SHOP_CUSTOMER" (doc := "The customer the payment method is saved to.")
  let migrations ← get "LANES_MIGRATIONS" "migrations"
    (doc := "The directory of the .sql files each run once, in the order of their names, at the start.")
  let stripe : Stripe.Account := match at_ with
    | some c => { secret := key, host := c.host, port := c.port, scheme := c.scheme }
    | none => { secret := key }
  return { host, stripe, webhookSecret, name := name.getD ⟨"shop", by decide⟩, currency, method, customer
           migrations }

def main (args : List String) : IO UInt32 := do
  let port ← match args.head? with
    | none => pure 8080
    | some raw =>
      match raw.toNat? with
      | some p =>
        if p < 65536 then pure p
        else IO.eprintln s!"shop: invalid port '{raw}' (must be 0..65535)"; return 2
      | none => IO.eprintln s!"shop: invalid port '{raw}' (must be 0..65535)"; return 2
  let s ← Environment.load setup "shop"
  let d : Serve.Deployment :=
    { config := { name := s.name, currency := s.currency, method := s.method, customer := s.customer }
      web := { webhookSecret := s.webhookSecret }, stripe := s.stripe
      server := { host := s.host, port := port.toUInt16 } }
  let database : Postgres.Database :=
    { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv)
      migrations := ← Postgres.Typed.readMigrations s.migrations }
  match ← (Serve.start database d).block with
  | .error problems =>
    Lanes.block database.close
    IO.eprintln "shop: not started: the database is not ready, or not as declared:"
    for p in problems do IO.eprintln s!"  {p}"
    return 1
  | .ok running =>
    IO.println s!"shop listening on http://{s.host}:{running.port}"
    (← IO.getStdout).flush
    Lanes.block (running.stopOnSignal 10000)
    Lanes.block database.close
    return 0
