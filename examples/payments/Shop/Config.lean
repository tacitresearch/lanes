import Lanes

/-!
# Shop configuration

What `shop` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`) and its own: the Stripe account it charges, its webhook's secret, its name
there, and what every order is charged in and to. `Shop.Serve.app` turns a `Setup` into the
binary's `App.Config`.
-/

namespace Shop

open Lanes

namespace Stripe

/-- What an application is called at its Stripe account: at most 200 characters, none a colon.
It comes before a job's run in an idempotency key (`Jobs.Run.key`), which Stripe keeps by the
account, so two databases that charge one account take two names. -/
abbrev Name := {s : String // s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':'}

/-- The name `s` is, if it is one. -/
def Name.of? (s : String) : Option Name :=
  if h : s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':' then some ⟨s, h⟩ else none

instance : Environment.Value Name :=
  .refine Name.of? (·.val) "a name of at most 200 characters with no colon"

/-- The name as the library's job keys take it: text with no colon (`Jobs.KeyName`). -/
def Name.toKeyName (n : Name) : Db.Jobs.KeyName := ⟨n.val, n.property.2⟩

/-- Where Stripe's API is: an `https` origin, or an `http` one to `localhost` or a loopback address
(a fake Stripe in the tests), so that the secret key never crosses a network in clear text. -/
structure Origin where
  host : String
  port : UInt16
  scheme : Http.Client.Scheme
  deriving DecidableEq, Repr

/-- Stripe's own API. -/
def Origin.api : Origin := { host := "api.stripe.com", port := 443, scheme := .https }

/-- The origin `url` names (`Http.Client.Call.at`), unless it is `http` to a host other than
`localhost` or a loopback address. -/
def Origin.parse? (url : String) : Option Origin := do
  let c ← Http.Client.Call.at url { method := .post, path := [] }
  if c.scheme == .https || c.host == "localhost" || (Ip.parse c.host).any (·.isLoopback) then
    some { host := c.host, port := c.port, scheme := c.scheme }
  else none

/-- The origin as a URL, as `Origin.parse?` reads it. -/
def Origin.text (o : Origin) : String :=
  let call : Http.Client.Call :=
    { host := o.host, port := o.port, scheme := o.scheme, request := { method := .post, path := [] } }
  s!"{if o.scheme == .https then "https" else "http"}://{call.authority}"

instance : Environment.Value Origin :=
  .refine Origin.parse? Origin.text "an origin, https://host[:port], or http:// to localhost or a loopback address"

/-- The Stripe account a shop charges, and where its API is. -/
structure Account where
  /-- The account's secret key, `sk_test_…` or `sk_live_…`. -/
  secret : Secret
  origin : Origin := .api
  deriving DecidableEq, Repr

/-- How long Stripe keeps an idempotency key. A repeat after it is a payment of its own. -/
def keyLifetime_ms : Nat := 24 * 3600 * 1000

end Stripe

/-- A currency as Stripe names it: a three-letter ISO code in lower case (`usd`). -/
abbrev Currency := {s : String // s.length = 3 ∧ ∀ c ∈ s.toList, c.isLower}

/-- The currency `s` names, if it is three lower-case letters. -/
def Currency.of? (s : String) : Option Currency :=
  if h : s.length = 3 ∧ ∀ c ∈ s.toList, c.isLower then some ⟨s, h⟩ else none

instance : Environment.Value Currency :=
  .refine Currency.of? (·.val) "a three-letter ISO currency code in lower case, as usd"

/-- What the shop is called: its binary's name, and its name at its Stripe account unless
`STRIPE_NAME` gives another. -/
def appName : Stripe.Name := ⟨"shop", by decide⟩

/-- What the shop's domain is configured with: how its charge worker works the outbox, what each
order is charged in and to, and its webhook's secret. -/
structure Config where
  /-- How the outbox of charges is worked: attempts, lease and backoff. -/
  jobs : Db.Jobs.Config := { attempts_max := 5, lease_ms := 30000, backoff_ms := 1000 }
  /-- How long an attempt waits for Stripe: under the lease, so that it has ended before another
  worker may claim its charge. -/
  attempt_ms : Nat := 10000
  attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide
  /-- How long the charge worker waits between rounds that find nothing due. -/
  poll_ms : Nat := 1000
  /-- How long after an order was placed its charge is still sent: under the 24 hours Stripe
  keeps an idempotency key. -/
  key_ms : Fin Stripe.keyLifetime_ms := ⟨12 * 3600 * 1000, by decide⟩
  /-- What the shop is called at its Stripe account: before a charge's id in its idempotency
  key, and in the metadata of its payments. Two databases that charge one account take two
  names. -/
  name : Stripe.Name := appName
  /-- The currency of every order. -/
  currency : Currency := ⟨"usd", by decide⟩
  /-- The payment method every order is charged to, where a shop that keeps its customers'
  methods would name each order's. It has no default: a test method charged with a live key
  fails every charge, where a method missing stops the shop at start. -/
  method : String
  /-- The customer the method is saved to. -/
  customer : Option String := none
  /-- The secret of the webhook's endpoint at Stripe, `whsec_…`. -/
  webhookSecret : Secret
  /-- How far from the time it arrives a webhook may have been signed, either way: Stripe's
  libraries take five minutes. -/
  tolerance_s : Nat := 300

/-- What the shop reads from its environment at start: the library's settings (`App.envReader`),
its domain's `Config`, and the Stripe account its charge worker calls. -/
structure Setup where
  /-- The settings every Lanes binary reads: where it listens and its database. -/
  env : App.EnvConfig
  /-- The domain's configuration. -/
  config : Config
  /-- The account the charge worker calls. -/
  stripe : Stripe.Account

open Environment in
/-- The shop's variables, each checked once at start: `shop` refuses to start with a list of
every one that is not valid. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader .store
  let key ← secret "STRIPE_SECRET_KEY"
    (doc := "The Stripe account's secret key, sk_test_… or sk_live_….")
  let webhookSecret ← secret "STRIPE_WEBHOOK_SECRET"
    (doc := "The secret of the webhook's endpoint at Stripe, whsec_…, for POST /stripe/webhook.")
  distinct [("STRIPE_SECRET_KEY", some key.reveal.toUTF8),
    ("STRIPE_WEBHOOK_SECRET", some webhookSecret.reveal.toUTF8)]
  let origin ← get "STRIPE_URL" Stripe.Origin.api
    (doc := "Stripe's origin: override only for tests, with a fake Stripe on localhost.")
  let name ← get "STRIPE_NAME" appName
    (doc := "What the shop is called at the account: before a charge's id in its idempotency \
      key and in its payments' metadata. One for each database that charges the account.")
  let currency ← get "SHOP_CURRENCY" (⟨"usd", by decide⟩ : Currency)
    (doc := "The currency of every order, as Stripe names it.")
  let method ← need "SHOP_PAYMENT_METHOD"
    (doc := "The payment method every order is charged to: one saved to SHOP_CUSTOMER, or with \
      an sk_test_ key a test method, as pm_card_visa.")
  let customer ← opt "SHOP_CUSTOMER" (doc := "The customer the payment method is saved to.")
  return { env, stripe := { secret := key, origin }
           config := { name, currency, method, customer, webhookSecret } }

end Shop
