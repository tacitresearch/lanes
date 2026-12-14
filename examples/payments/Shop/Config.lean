import Lanes

/-!
What the shop is started with, read once from the environment (`setup`): the Stripe account it
charges, its webhook's secret, its name there, and what every order is charged in and to.
`Shop.Serve.ofSetup` turns a `Setup` into the binary's `App.Config`.
-/

namespace Shop

open Lanes

namespace Stripe

/-- What an application is called at its Stripe account: at most 200 characters, none a colon.
It comes before a job's id in an idempotency key, which Stripe keeps by the account, so two
databases that charge one account take two names. -/
abbrev Name := {s : String // s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':'}

/-- The name `s` is, if it is one. -/
def Name.of? (s : String) : Option Name :=
  if h : s.length ≤ 200 ∧ ∀ c ∈ s.toList, c ≠ ':' then some ⟨s, h⟩ else none

instance : Environment.Value Name :=
  .refine Name.of? (·.val) "a name of at most 200 characters with no colon"

/-- The Stripe account a shop charges, and where its API is. -/
structure Account where
  /-- The account's secret key, `sk_test_…` or `sk_live_…`. -/
  secret : Secret
  host : String := "api.stripe.com"
  port : UInt16 := 443
  scheme : Http.Client.Scheme := .https
  deriving DecidableEq, Repr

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

/-- What the shop is started with: the library's settings (`App.envReader`) and its own. -/
structure Setup where
  env : App.EnvConfig
  stripe : Stripe.Account
  /-- The secret of the webhook's endpoint at Stripe, `whsec_…`. -/
  webhookSecret : Secret
  name : Stripe.Name
  currency : Currency
  /-- The payment method every order is charged to. -/
  method : String
  /-- The customer `method` is saved to. -/
  customer : Option String

open Environment in
/-- The shop's variables, each checked once at start: `shop` refuses to start with a list of
every one that is not valid. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let key ← secret "STRIPE_SECRET_KEY"
    (doc := "The Stripe account's secret key, sk_test_… or sk_live_….")
  let webhookSecret ← secret "STRIPE_WEBHOOK_SECRET"
    (doc := "The secret of the webhook's endpoint at Stripe, whsec_…, for POST /stripe/webhook.")
  distinct [("STRIPE_SECRET_KEY", some key.reveal.toUTF8),
    ("STRIPE_WEBHOOK_SECRET", some webhookSecret.reveal.toUTF8)]
  let url : Environment.Var :=
    { name := "STRIPE_URL", doc := "Stripe's origin: override only for tests."
      default := some "https://api.stripe.com" }
  let at_ ← field url fun url =>
    (Http.Client.Call.at url { method := .post, path := [] }).elim
      (.error "not an origin, https://host[:port]") .ok
  let name ← get "STRIPE_NAME" appName
    (doc := "What the shop is called at the account: before a charge's id in its idempotency \
      key and in its payments' metadata. One for each database that charges the account.")
  let currency ← get "SHOP_CURRENCY" (⟨"usd", by decide⟩ : Currency)
    (doc := "The currency of every order, as Stripe names it.")
  let method ← get "SHOP_PAYMENT_METHOD" "pm_card_visa"
    (doc := "The payment method every order is charged to: a test method, or one saved to \
      SHOP_CUSTOMER.")
  let customer ← opt "SHOP_CUSTOMER" (doc := "The customer the payment method is saved to.")
  let stripe : Stripe.Account := match at_ with
    | some c => { secret := key, host := c.host, port := c.port, scheme := c.scheme }
    | none => { secret := key }
  return { env, stripe, webhookSecret, name, currency, method, customer }

end Shop
