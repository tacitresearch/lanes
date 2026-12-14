# payments

```bash
lake build --wfail
lake test
LANES_REQUIRE=postgres ../../scripts/with-postgres lake test
lake test -- --large
export STRIPE_SECRET_KEY=sk_test_placeholder STRIPE_WEBHOOK_SECRET=whsec_placeholder \
  SHOP_PAYMENT_METHOD=pm_card_visa STRIPE_URL=http://127.0.0.1:12111   # or fill in .env
lake exe shop --memory 8080
DATABASE_URL=sqlite:shop.db lake exe shop 8080
DATABASE_URL=sqlite:shop.db lake exe shop --worker-only 8081
DATABASE_URL=sqlite:shop.db lake exe shop cli status 1
lake exe lanesReach --app .
lake exe lanesReach --app . --receipt --write
lake exe shop --env-example > .env.example
```

Run `lake build --wfail && lake test && lake exe lanes lint && lake exe lanesReach --app .` before
finishing, and from the repository's root `python3 scripts/app_mutants.py payments` after
changing the shop's code or its theorems.

Before writing a helper, search the API docs: <https://tacitresearch.github.io/lanes/Lanes.html>. The
`Lanes` page indexes the library's areas, `Lanes.Testing` and the services included, and each
module it lists says what it gives, when to use it, and what it replaces. A query, cookie, form, request or test
helper the library has is used from it, not written again here.

Each file has one place: what the shop is started with in `Shop/Config.lean`, the Stripe client
in `Shop/Services/Stripe.lean`, tables in `Shop/Schema.lean`, migrations in
`Shop/Migrations.lean`, transactions and commands in `Shop/Domain.lean`, the charge worker and
`writes` in `Shop/Jobs.lean`, routes and the `Said` table of answers in `Shop/Web.lean`, how it
runs in `Shop/Serve.lean`, the models in `Shop/Model/`, theorems in `Proofs/`, and checks in
`Tests/`. `lanes lint` checks what each imports; the tests import no proof, so `lake test` runs
while a proof is broken.

Every answer, over HTTP and on the CLI, is said by `Web.Said`: each endpoint has its own reply
type, and a new outcome is a new arm there, not a response built in a handler. A command changed
or added keeps `ShopInv` (`Shop.writes_preserves`) and needs a theorem of what it stores; the
receipt lists it. `ShopInv` is written once, in `Shop/Domain.lean`, `deriving Decidable`: the
proofs keep it and the model check checks it (`shopInv`).

Settings are environment variables read once at start (`Shop.setup`), from the process and from
`.env` (a filled-in copy of `.env.example`, gitignored), where the process wins. `.env.example` is
what `shop --env-example` prints from the reader; `lanesReach --app .` fails when it is stale.

`SPEC.md` is what is proved of this application: its commands, migrations, routes and the
statements of its gated theorems. `lanesReach --app .` fails when it is not what the build says,
and `--receipt --write` rewrites it: review its diff like code.
