# What is proved of `payments`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- `Shop.writes` (`Shop/Jobs.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- `Shop.onChargeAnswered`: commits by `Shop.onChargeAnswered_saves`
- `Shop.onChargeFinished`: commits by `Shop.onChargeFinished_saves`, `Shop.onChargeFinished_keeps_id`
- `Shop.placeOrder`: commits by `Shop.placeOrder_places`, `Shop.placeOrder_refuses`
- `Shop.webhookTxn`: commits by `Shop.webhookTxn_pays`, `Shop.webhookTxn_declines`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shop.Web.router` (`Shop/Web.lean`)
  - POST `/orders` (`placeOrder`): anonymous, CSRF check off
  - GET `/orders/:int64` (`orderStatus`): anonymous
  - POST `/stripe/webhook` (`stripeWebhook`): anonymous, CSRF check off
  - Auth scheme in `Shop.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Shop.charged_at_most_once`: **An order is charged at most once.** In every state `Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only the shop's router commands and call nothing outside, and the payment service's model: the service has made at most one payment for each order, seen or not. Every interleaving of the tasks' steps is a run, with crashes, store calls failed or not answered that commit late or never, attempts not answered, webhooks, and moves of the clock. The payment service's model keeps every idempotency key for good; beside a Stripe that forgets them, see `Shop.Expiry.charged_at_most_once`.
  ```lean
  ∀ {F R : Type} [inst : BEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)]
    [LawfulBEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ {workers : Nat} {answers : Shop.Held → Nat → List Shop.Stripe.Answer} {todo : List F}
        {events : Shop.Held → List (Shop.Event × List F)} {faults : Lanes.Check.Service.Faults}
        {maxDeliveries : Nat} {idleRounds : Bool} {tasks_max : Nat},
        (Lanes.Check.Service.model
                (Shop.service config front workers answers todo events faults maxDeliveries idleRounds
                  tasks_max)).toSpec.Invariant
          fun s ↦
          ∀ (order : Int64),
            (List.filter (fun x ↦ x.request.order == order) s.outside.slots).length ≤ 1
  ```
- `Shop.charged_preserves`: **Every order is charged**, in every database a transaction of the shop leaves.
  ```lean
  ∀ (config : Shop.Config) {R : Type} (txn : (Shop.writes config).Txn R) (m : Lanes.Moment)
    (db : Shop.ShopDb),
    Shop.ShopInv db →
      Lanes.Db.DbM.wp ((Shop.writes config).alphabet.run txn) (fun x db' ↦ Shop.Charged db') m db
  ```
- `Shop.charged_store_always`: `ShopInv` holds in every database the store reaches across every sequence of the shop's transactions: commands, the workers', and the pruner's.
  ```lean
  ∀ (config : Shop.Config),
    (Lanes.Db.DbM.Semantics.spec (Shop.writes config).alphabet Shop.ShopDb.empty).Invariant fun w ↦
      Shop.ShopInv w.db
  ```
- `Shop.charged_sql_always`: Every raw database the store reaches, running every transaction of the shop as SQL, stores a `ShopDb` satisfying `ShopInv`.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).Always Shop.ShopInv
  ```
- `Shop.pruneTasks_preserve`: **Pruning keeps every order charged**: each transaction of `Shop.pruneTasks` keeps `ShopInv`, whatever its cutoff.
  ```lean
  ∀ (config : Shop.Config) (t : Lanes.Db.PruneTask Shop.ShopDb Shop.ShopError),
    t ∈ Shop.pruneTasks config → t.Preserves Shop.ShopInv
  ```
- `Shop.writes_preserves`: Each component of `Shop.writes` keeps `ShopInv`: the router's commands, the charge worker, and the prune task.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).Preserves Shop.ShopInv
  ```
- `Shop.writes_stepPreserves_paid`: Each component of `Shop.writes` keeps `.paid` orders and their amounts monotonic (`PaidMonotonic`) from every `ShopInv` state.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).StepPreserves Shop.ShopInv Shop.PaidMonotonic
  ```
- `Shop.paid_step_sql`: Every single SQL store step of the shop satisfies `PaidMonotonic` between its pre- and post-state `ShopDb` representations.
  ```lean
  ∀ (config : Shop.Config),
    (Lanes.Db.DbM.Semantics.sqlSpec (Shop.writes config).alphabet
          (Lanes.Db.Sql.State.empty Shop.ShopDb.schema)).StepInvariant
      fun raw raw' ↦
      ∃ db db',
        Lanes.Db.DbState.Stores raw.db db ∧
          Lanes.Db.DbState.Stores raw'.db db' ∧
            Shop.ShopInv db ∧ Shop.ShopInv db' ∧ Shop.PaidMonotonic db db'
  ```
- `Shop.paid_monotonic_sql`: Across any multi-step SQL history of commits and crashes from any reachable raw database storing a `ShopInv` state where order `id` is `.paid`, the resulting raw database still stores order `id` as `.paid` with the exact same `amount`.
  ```lean
  ∀ (config : Shop.Config) {raw raw' : Lanes.Db.DbM.Semantics.Snapshot Lanes.Db.Sql.State}
    {ls : List (Lanes.Db.DbM.Semantics.Event (Shop.writes config).Txn)},
    (Lanes.Db.DbM.Semantics.sqlSpec (Shop.writes config).alphabet
            (Lanes.Db.Sql.State.empty Shop.ShopDb.schema)).MTr
        raw ls raw' →
      ∀ {db : Shop.ShopDb},
        Lanes.Db.DbState.Stores raw.db db →
          Shop.ShopInv db →
            ∀ {id : Int64} {o : Shop.Order},
              db.orders.get id = some o →
                o.status = Shop.Status.paid →
                  ∃ db',
                    Lanes.Db.DbState.Stores raw'.db db' ∧
                      Shop.ShopInv db' ∧
                        ∃ o',
                          db'.orders.get id = some o' ∧
                            o'.status = Shop.Status.paid ∧ o'.amount = o.amount
  ```
- `Shop.cmdHandler_safe`: A router command of the shop is `Lease.Safe`: it keeps `ShopInv` and every job of the charges table.
  ```lean
  ∀ {R : Type} (cmd : Shop.Cmd R),
    Lanes.Db.Lease.Safe Shop.ShopInv Shop.charges (Shop.cmdHandler.run cmd)
  ```
- `Shop.route_noCalls`: Whatever the request, its task commits only the shop's router commands (`Cmd`) and calls nothing outside.
  ```lean
  ∀ {R : Type} (config : Shop.Config) (settings : Shop.Web.Settings)
    (observe : Lanes.Http.Response → R) (request : Lanes.Http.Request),
    Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t)
      (Shop.route config settings observe request)
  ```
- `Shop.classify_fatal`: A charge is failed at once only when Stripe rejected it, with a status other than `429`: never after a repeat refused or an answer that leaves the payment uncertain. Its note is the status and Stripe's code.
  ```lean
  ∀ {a : Shop.Stripe.Answer} {why : String},
    Shop.classify a = Lanes.Db.Jobs.Verdict.fatal why →
      ∃ status code,
        a = Shop.Stripe.Answer.rejected status code ∧
          status ≠ 429 ∧ why = toString status ++ toString " " ++ toString code
  ```
- `Shop.classify_rejected`: A rejection other than a `429` fails the charge at once.
  ```lean
  ∀ (status : Nat) (code : String),
    status ≠ 429 →
      Shop.classify (Shop.Stripe.Answer.rejected status code) =
        Lanes.Db.Jobs.Verdict.fatal (toString status ++ toString " " ++ toString code)
  ```
- `Shop.hook?_create`: A webhook about the payment this shop made for a charge names that charge: the order and when it was placed by the payment's metadata, the amount by the payment's.
  ```lean
  ∀ (config : Shop.Config) (c : Shop.Charge) (intent : String) (status : Shop.Payments.Status),
    config.hook?
        { intent := intent, status := status, amount := (config.create c).amount,
          metadata := (config.create c).metadata } =
      some { id := intent, state := status, params := c }
  ```
- `Shop.hook?_other`: A webhook about a payment another shop of the account made says nothing to this one.
  ```lean
  ∀ (config other : Shop.Config),
    other.name ≠ config.name →
      ∀ (c : Shop.Charge) (intent : String) (status : Shop.Payments.Status),
        config.hook?
            { intent := intent, status := status, amount := (other.create c).amount,
              metadata := (other.create c).metadata } =
          none
  ```
- `Shop.hook?_named`: A webhook the shop takes is about a payment that carries the shop's name.
  ```lean
  ∀ {config : Shop.Config} {e : Shop.Stripe.Event} {w : Shop.Webhook},
    config.hook? e = some w →
      List.lookup "shop" e.metadata = some config.name.val ∧
        w.id = e.intent ∧ w.state = e.status ∧ Shop.Amount.ofNat? e.amount = some w.params.amount
  ```
- `Shop.settle_amount`: A webhook changes an order only of its payment's amount, and keeps its id and amount unchanged.
  ```lean
  ∀ {o o' : Shop.Order} {amount : Shop.Amount} {status : Shop.Payments.Status}
    {intentId : Option String},
    Shop.settle o amount status intentId = some o' →
      o.amount = amount ∧ o'.id = o.id ∧ o'.amount = o.amount
  ```
- `Shop.first_keeps`: The shop's pinned migrations (`Shop.migrations`) create `ShopDb.schema` with every table empty, and `ShopDb.empty` satisfies `AllKeyed ∧ Charged`.
  ```lean
  List.foldl (fun s m ↦ m.schema s) [] Shop.migrations = Shop.ShopDb.schema ∧
    (∀ (t : Lanes.Db.Sql.Table),
        t ∈ Shop.ShopDb.schema →
          (List.foldl (fun db m ↦ m.apply db) (Lanes.Db.Sql.State.empty []) Shop.migrations).rows
              t.name =
            []) ∧
      Shop.ShopInv Shop.ShopDb.empty
  ```
- `Shop.placeOrder_idempotent`: Replaying `placeOrder` under the same idempotency key and `(order, amount)` on the database the first commit left (`db'`) returns the recorded answer without mutating it. Only that immediate replay is covered: a replay after other commits, even with the key's row unchanged, is not.
  ```lean
  ∀ (key : String) (order : Shop.OrderId) (amount : Shop.Amount) (m m' : Lanes.Moment)
    (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shop.ShopDb} {r : Shop.Placed},
    Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db = Except.ok (r, db', i') →
      Lanes.Db.DbM.run (Shop.placeOrder key order amount) m' ids' i₂ db' = Except.ok (r, db', i₂)
  ```
- `Shop.placeOrder_payload_mismatch`: Reusing an `Idempotency-Key` with a different `(order', amount')` whose `placeHash` differs aborts with `ShopError.keyPayloadMismatch key`.
  ```lean
  ∀ (key : String) (order order' : Shop.OrderId) (amount amount' : Shop.Amount),
    Shop.placeHash order' amount' ≠ Shop.placeHash order amount →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shop.ShopDb}
        {r : Shop.Placed},
        Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db = Except.ok (r, db', i') →
          Lanes.Db.DbM.run (Shop.placeOrder key order' amount') m' ids' i₂ db' =
            Except.error (Shop.ShopError.keyPayloadMismatch key)
  ```
- `Shop.onChargeFinished_atomic`: Atomic `onEnd` saga rollback: if `onChargeFinished` aborts with `e`, the enclosing `finishWith` transaction aborts with `e` so neither the job row nor the order commits partially.
  ```lean
  ∀ (config : Shop.Config) (id lease now_ms : Int64) (v : Lanes.Db.Jobs.Verdict) (m : Lanes.Moment)
    (ids : Nat → Int64) (i : Nat) (db : Shop.ShopDb) {raw : Lanes.Db.Jobs.JobRow}
    {j : Lanes.Db.Jobs.Job Shop.Charge} {ending : Lanes.Db.Jobs.Ending Shop.Charge}
    {e : Shop.ShopError},
    db.charges.get id = some raw →
      Shop.charges.decodeJobRow raw = some j →
        j.status = Lanes.Db.Jobs.Status.pending ∧ j.lease = lease →
          j.id = id →
            Shop.charges.table.admits
                  (Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)).toRow =
                true →
              Shop.ShopDb.chargesRef.clashes db.charges
                    (Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)) =
                  false →
                Lanes.Db.Jobs.Ending.of? (config.jobs.finished now_ms j v) = some ending →
                  Lanes.Db.DbM.run (Shop.onChargeFinished config ending) m ids i
                        { orders := db.orders,
                          charges :=
                            (db.charges.update id fun x ↦
                                Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)).snd,
                          placed := db.placed } =
                      Except.error e →
                    Lanes.Db.DbM.run
                        (Shop.charges.finishWith config.jobs (Shop.onChargeFinished config) id lease
                          now_ms v)
                        m ids i db =
                      Except.error e
  ```
- `Shop.charges_oneLease`: **No two attempts in flight are of one charge under one lease.** In every state `Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only what a request issues (an order placed, a webhook), by runs whose leases stay within `Lease.lease_max`: at most one attempt in flight holds the lease its charge's pending row has, whatever crashes, fails, is not answered or commits late.
  ```lean
  ∀ {F R : Type} [inst : BEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)]
    [LawfulBEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ (workers : Nat) (answers : Shop.Held → Nat → List Shop.Stripe.Answer) (todo : List F)
        (events : Shop.Held → List (Shop.Event × List F)) (faults : Lanes.Check.Service.Faults)
        (maxDeliveries : Nat) (idleRounds : Bool) (tasks_max : Nat),
        ((Lanes.Check.Service.model
                  (Shop.service config front workers answers todo events faults maxDeliveries
                    idleRounds tasks_max)).constrainedSpec
              fun s ↦ Lanes.Db.Lease.fits Shop.charges s.db).Invariant
          fun s ↦
          Lanes.Db.Lease.OneLease (Lanes.Db.Lease.World.view Shop.charges s) = true ∧
            Lanes.Db.Lease.LeasesApart (Lanes.Db.Lease.World.view Shop.charges s) = true
  ```
- `Shop.charges_doneAnswered`: **A charge recorded done had the call of its run answered.** In every state `Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only what a request issues, and the payment service's model: the service answered a call under the run of every charge done, also when the finish was not answered and commits late.
  ```lean
  ∀ {F R : Type} [inst : BEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)]
    [LawfulBEq (F ⊕ Lanes.Db.Lease.Of Shop.Charge)] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ (workers : Nat) (answers : Shop.Held → Nat → List Shop.Stripe.Answer) (todo : List F)
        (events : Shop.Held → List (Shop.Event × List F)) (faults : Lanes.Check.Service.Faults)
        (maxDeliveries : Nat) (idleRounds : Bool) (tasks_max : Nat),
        (Lanes.Check.Service.model
                (Shop.service config front workers answers todo events faults maxDeliveries idleRounds
                  tasks_max)).toSpec.Invariant
          fun s ↦ Lanes.Db.Lease.DoneAnswered (Lanes.Db.Lease.World.view Shop.charges s) = true
  ```
- `Shop.request_leaseKeeps`: A command a request issues keeps the charges' ids, their keys apart and every lease.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → Shop.charges.LeaseKeeps t
  ```
- `Shop.request_keeps`: A command a request issues keeps every job of the charges table, and records none done.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → Shop.charges.Keeps t ∧ Shop.charges.KeepsDone t
  ```
- `Shop.onChargeFinished_leases`: Recording a charge ended keeps every lease and its bound, and records no job done.
  ```lean
  ∀ (config : Shop.Config) (e : Lanes.Db.Jobs.Ending Shop.Charge),
    Shop.charges.LeaseKeeps (Shop.onChargeFinished config e) ∧
      Shop.charges.KeepsDone (Shop.onChargeFinished config e) ∧
        Shop.charges.BoundKeeps (Shop.onChargeFinished config e)
  ```
- `Shop.onChargeAnswered_fenced`: Lease-fencing of `onChargeAnswered`: when `charges.finishWith` returns `false` (for example on a stale lease), `Lease.finish` with `onChargeAnswered` commits `(false, db₁, i₁)` without modifying `orders` (`db₁.orders = db.orders`).
  ```lean
  ∀ (config : Shop.Config) (job : Lanes.Db.Jobs.Job Shop.Charge) (verdict : Lanes.Db.Jobs.Verdict)
    (intent : String) (st : Shop.Payments.Status) {m : Lanes.Moment} {ids : Nat → Int64} {i i₁ : Nat}
    {db db₁ : Shop.ShopDb},
    Lanes.Db.DbM.run
          (Shop.charges.finishWith config.jobs (Shop.onChargeFinished config) job.id job.lease
            (Int64.ofNat m.now_ms) verdict)
          m ids i db =
        Except.ok (false, db₁, i₁) →
      Lanes.Db.DbM.run
            (Lanes.Db.Lease.finish Shop.charges config.jobs (Shop.onChargeFinished config) job verdict
              (some (Shop.Stripe.Answer.made intent st)) Shop.onChargeAnswered)
            m ids i db =
          Except.ok (false, db₁, i₁) ∧
        db₁.orders = db.orders
  ```
- `Shop.onChargeAnswered_leases`: Recording Stripe's answer on the order keeps every lease and its bound, and records no job done.
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (a : Shop.Stripe.Answer) (v : Lanes.Db.Jobs.Verdict),
    Shop.charges.LeaseKeeps (Shop.onChargeAnswered j a v) ∧
      Shop.charges.KeepsDone (Shop.onChargeAnswered j a v) ∧
        Shop.charges.BoundKeeps (Shop.onChargeAnswered j a v)
  ```
- `Shop.stripe_records`: The payment service records each answer the shop's `classify` reads as `ok`: a payment made, never a repeat refused.
  ```lean
  ∀ (config : Shop.Config) (maxDeliveries : Nat),
    Lanes.Db.Lease.Records (Shop.stripe maxDeliveries) fun a ↦
      decide (config.lease.classify a = Lanes.Db.Jobs.Verdict.ok)
  ```
- `Shop.shopInv_ofApp`: **`ShopInv` holds across `Check.Service.ofApp` (`Shop.shopInv_ofApp`)**: HTTP requests through `Web.router`, the `Shop.writes` charge worker, and the `Shop.pruneTasks` pruner preserve `ShopInv` under arbitrary interleavings, crashes, store failures, and late `COMMIT`s.
  ```lean
  ∀ {R D OE : Type} (config : Shop.Config) (settings : Shop.Web.Settings) (initDb : Shop.ShopDb)
    (requests : List Lanes.Http.Request) (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Shop.ShopDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Shop.writes config) Empty)
          (Lanes.Check.Service.AppReply (Shop.writes config) Empty) OE)
        Shop.shopInv_ofApp._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Shop.writes config) Empty)) fun x x_1 ↦
        []),
    Shop.ShopInv initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Shop.writes config) (Shop.Web.router config settings) initDb
                requests observe scenario outside answers)).toSpec.Invariant
        fun s ↦ Shop.ShopInv s.db
  ```
- `Shop.onChargeAnswered_saves`: **A payment made is saved on its order.** When Stripe answers a charge with a payment made and the charge's order is stored under its id, `onChargeAnswered` commits, saves the PaymentIntent's id on that order, and leaves every other order and every other table as it was.
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (intent : String) (st : Shop.Payments.Status)
    (v : Lanes.Db.Jobs.Verdict) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.orders.get j.work.order = some o →
      o.id = j.work.order →
        Lanes.Db.DbM.wpTotal (Shop.onChargeAnswered j (Shop.Stripe.Answer.made intent st) v)
          (fun x db' ↦
            db'.orders.get j.work.order =
                some
                  { id := o.id, amount := o.amount, status := o.status,
                    stripeChargeId := some intent } ∧
              (∀ (k : Int64), k ≠ j.work.order → db'.orders.get k = db.orders.get k) ∧
                db'.charges = db.charges ∧ db'.placed = db.placed)
          m db
  ```
- `Shop.onChargeFinished_saves`: **A charge done is saved on its order.** When a charge ends done, its order is stored under its id and has no charge id yet, `onChargeFinished` commits, saves the charge's idempotency key on that order, and leaves every other order and every other table as it was.
  ```lean
  ∀ (config : Shop.Config) (j : Lanes.Db.Jobs.Job Shop.Charge) {m : Lanes.Moment} {db : Shop.ShopDb}
    {o : Shop.Order},
    db.orders.get j.work.order = some o →
      o.id = j.work.order →
        o.stripeChargeId = none →
          Lanes.Db.DbM.wpTotal (Shop.onChargeFinished config (Lanes.Db.Jobs.Ending.done j))
            (fun x db' ↦
              db'.orders.get j.work.order =
                  some
                    { id := o.id, amount := o.amount, status := o.status,
                      stripeChargeId := some (Shop.Stripe.jobKey config.name j.run) } ∧
                (∀ (k : Int64), k ≠ j.work.order → db'.orders.get k = db.orders.get k) ∧
                  db'.charges = db.charges ∧ db'.placed = db.placed)
            m db
  ```
- `Shop.webhookTxn_pays`: **A payment succeeded pays its order.** When a webhook says the payment of an order's amount succeeded, the order is stored under its id and is not paid yet, `webhookTxn` commits, stores the order paid with the PaymentIntent's id, and leaves every other order and every other table as it was.
  ```lean
  ∀ (w : Shop.Webhook) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.orders.get w.params.order = some o →
      o.id = w.params.order →
        o.amount = w.params.amount →
          w.state = Shop.Payments.Status.succeeded →
            o.status ≠ Shop.Status.paid →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun x db' ↦
                  db'.orders.get w.params.order =
                      some
                        { id := o.id, amount := o.amount, status := Shop.Status.paid,
                          stripeChargeId := some w.id } ∧
                    (∀ (k : Int64), k ≠ w.params.order → db'.orders.get k = db.orders.get k) ∧
                      db'.charges = db.charges ∧ db'.placed = db.placed)
                m db
  ```
- `Shop.placeOrder_places`: **An order placed is stored with its charge and its key.** Under a key not used yet, for an order not placed yet whose charge the outbox can take (no row at its id or under its key, and the row fits), `placeOrder` commits, answers `placed`, and stores the order, its pending charge and the key's entry, leaving every other row of the three tables as it was.
  ```lean
  ∀ (key : String) (order : Shop.OrderId) (amount : Shop.Amount) {m : Lanes.Moment}
    {db : Shop.ShopDb},
    db.placed.get key = none →
      db.orders.get order.val = none →
        db.charges.get order.val = none →
          Shop.charges.fitsHeadroom (Shop.placedCharge (Int64.ofNat m.now_ms) order amount) = true →
            Shop.ShopDb.chargesRef.clashes db.charges
                  (Shop.charges.encodeJobRow
                    (Shop.placedCharge (Int64.ofNat m.now_ms) order amount)) =
                false →
              Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
                (fun r db' ↦
                  r = Shop.Placed.placed ∧
                    db'.orders.get order.val =
                        some { id := order.val, amount := amount, status := Shop.Status.placed } ∧
                      (∀ (k : Int64), k ≠ order.val → db'.orders.get k = db.orders.get k) ∧
                        db'.charges.get order.val =
                            some
                              (Shop.charges.encodeJobRow
                                (Shop.placedCharge (Int64.ofNat m.now_ms) order amount)) ∧
                          (∀ (k : Int64), k ≠ order.val → db'.charges.get k = db.charges.get k) ∧
                            db'.placed.get key =
                                some (Shop.placedEntry key order amount (Int64.ofNat m.now_ms)) ∧
                              ∀ (k : String), k ≠ key → db'.placed.get k = db.placed.get k)
                m db
  ```
- `Shop.Expiry.charged_at_most_once`: **An order is charged at most once beside a Stripe whose keys expire.** While `key_ms` and twice the skew of the clocks are within the lifetime of Stripe's keys, in every state the worker's attempts reach beside Stripe, whichever steps are offered: Stripe has made at most one payment for each order, whenever its clock moves, whatever the shop's clocks read within `skew` of it, and whichever keys it forgets after their lifetime.
  ```lean
  ∀ (config : Shop.Config) (skew : Nat),
    ↑config.key_ms + 2 * skew ≤ Shop.Stripe.keyLifetime_ms →
      ∀ (offer : Shop.Expiry.World → List Shop.Expiry.Step),
        (Shop.Expiry.machine config.send skew offer).toSpec.Invariant fun s ↦
          ∀ (order : Int64), (Shop.Expiry.payments s order).length ≤ 1
  ```
- `Shop.Expiry.attempt_charges`: **An attempt within its key's time makes the payment.** For a charge placed that Stripe has no key of, an attempt decided within `skew` of Stripe's clock and within `key_ms` of the charge's stamp is a step, and after it Stripe has the charge's key, taken now and kept.
  ```lean
  ∀ (config : Shop.Config) (skew : Nat) {s : Shop.Expiry.World} {c : Shop.Charge} {read_ms : Nat},
    c ∈ s.placed →
      Shop.Expiry.near skew read_ms s.now_ms = true →
        read_ms < c.placed_ms.toNatClampNeg + ↑config.key_ms →
          (∀ (k : Shop.Expiry.Key),
              k ∈ s.keys → k.key ≠ Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run) →
            Shop.Expiry.step config.send skew s (Shop.Expiry.Step.attempt c read_ms) =
              some
                { now_ms := s.now_ms, placed := s.placed,
                  keys :=
                    { key := Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run, work := c,
                        at_ms := s.now_ms, kept := true } ::
                      s.keys,
                  unsent := s.unsent }
  ```
- `Shop.Expiry.send_within`: **Within its key's time an attempt is sent**, under the key of its run.
  ```lean
  ∀ (config : Shop.Config) (call : Lanes.Db.Lease.Call Shop.Charge) {now_ms : Nat},
    now_ms < call.work.placed_ms.toNatClampNeg + ↑config.key_ms →
      config.send call now_ms =
        Shop.Send.send (Shop.Stripe.jobKey config.name call.run) (config.create call.work)
  ```
- `Shop.Expiry.send_past`: **Past its key's time an attempt is given up**, with an answer that fails the charge and is not tried again.
  ```lean
  ∀ (config : Shop.Config) (call : Lanes.Db.Lease.Call Shop.Charge) {now_ms : Nat},
    call.work.placed_ms.toNatClampNeg + ↑config.key_ms ≤ now_ms →
      config.send call now_ms = Shop.Send.giveUp Shop.expired ∧
        Shop.classify Shop.expired = Lanes.Db.Jobs.Verdict.fatal "400 idempotency_key_expired"
  ```
- `Shop.webhookTxn_declines`: **A payment declined declines its order.** When a webhook says the payment of an order's amount was declined (`requiresPaymentMethod`), the order is stored under its id and is still `placed`, `webhookTxn` commits, stores the order declined with the PaymentIntent's id, and leaves every other order and every other table as it was.
  ```lean
  ∀ (w : Shop.Webhook) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.orders.get w.params.order = some o →
      o.id = w.params.order →
        o.amount = w.params.amount →
          w.state = Shop.Payments.Status.requiresPaymentMethod →
            o.status = Shop.Status.placed →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun x db' ↦
                  db'.orders.get w.params.order =
                      some
                        { id := o.id, amount := o.amount, status := Shop.Status.declined,
                          stripeChargeId := some w.id } ∧
                    (∀ (k : Int64), k ≠ w.params.order → db'.orders.get k = db.orders.get k) ∧
                      db'.charges = db.charges ∧ db'.placed = db.placed)
                m db
  ```
- `Shop.Expiry.kept_of_sent`: A key Stripe has for the order of a charge sent within its key's time is one it still keeps: the request arrives before the key's lifetime is over.
  ```lean
  ∀ {config : Shop.Config} {skew : Nat} {s : Shop.Expiry.World} {c : Shop.Charge} {read_ms : Nat}
    {k : Shop.Expiry.Key},
    ↑config.key_ms + 2 * skew ≤ Shop.Stripe.keyLifetime_ms →
      Shop.Expiry.Inv config skew s →
        k ∈ s.keys →
          c ∈ s.placed →
            k.work.order = c.order →
              Shop.Expiry.near skew read_ms s.now_ms = true →
                read_ms < c.placed_ms.toNatClampNeg + ↑config.key_ms →
                  k.kept = true ∧ k.key = Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run
  ```
- `Shop.onChargeFinished_keeps_id`: **A charge done leaves Stripe's id on its order.** When a charge ends done and its order already has a charge id, as it has once Stripe answered (`onChargeAnswered_saves`), `onChargeFinished` commits and leaves the database as it was.
  ```lean
  ∀ (config : Shop.Config) (j : Lanes.Db.Jobs.Job Shop.Charge) {m : Lanes.Moment} {db : Shop.ShopDb}
    {o : Shop.Order} {id : String},
    db.orders.get j.work.order = some o →
      o.stripeChargeId = some id →
        Lanes.Db.DbM.wpTotal (Shop.onChargeFinished config (Lanes.Db.Jobs.Ending.done j))
          (fun x db' ↦ db' = db) m db
  ```
- `Shop.placeOrder_refuses`: **An order placed already is refused under a new key.** Under a key not used yet, for an order that is stored, `placeOrder` commits, answers `refused`, and records the key with that answer, leaving the orders, the charges and every other key as they were.
  ```lean
  ∀ (key : String) (order : Shop.OrderId) (amount : Shop.Amount) {m : Lanes.Moment} {db : Shop.ShopDb}
    {o : Shop.Order},
    db.placed.get key = none →
      db.orders.get order.val = some o →
        Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
          (fun r db' ↦
            r = Shop.Placed.refused ∧
              db'.orders = db.orders ∧
                db'.charges = db.charges ∧
                  db'.placed.get key =
                      some (Shop.refusedEntry key order amount (Int64.ofNat m.now_ms)) ∧
                    ∀ (k : String), k ≠ key → db'.placed.get k = db.placed.get k)
          m db
  ```
- `Shop.router_routesDisjoint`: No two routes answer one request or share a name, and the sub-router's name is its own: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (config : Shop.Config) (s : Shop.Web.Settings),
    Lanes.Http.Router.routesDisjoint (Shop.Web.router config s) = true
  ```

## 5. The propositions those statements name
- `Shop.IsRequest`: The transaction is a router command of the shop's (`Cmd`: an order placed or a webhook).
  ```lean
  fun {β} t ↦ ∃ cmd, t = Shop.cmdHandler.run cmd
  ```
- `Shop.ShopInv`: Combined database invariant: every charge row is keyed by its own order id and runs once, every placed order has its corresponding charge row, and every order row is keyed by its own id.
  ```lean
  fun db ↦ Shop.AllKeyed db ∧ Shop.Charged db ∧ Shop.OrdersKeyed db
  ```
- `Shop.Charged`: Every order in `ShopDb.orders` has its corresponding charge row in `ShopDb.charges`.
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      db.orders.get id = some o →
        ∃ r j,
          db.charges.get id = some r ∧
            Shop.charges.decodeJobRow r = some j ∧ j.id = id ∧ j.work.order = id
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Shop.PaidMonotonic`: Once an order reaches `.paid`, no transaction ever deletes it, changes its `.paid` status, or alters its `amount`.
  ```lean
  fun db db' ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      db.orders.get id = some o →
        o.status = Shop.Status.paid →
          ∃ o', db'.orders.get id = some o' ∧ o'.status = Shop.Status.paid ∧ o'.amount = o.amount
  ```
- `Shop.placedCharge`: The charge `placeOrder` enqueues for an order placed at `now_ms`.
  ```lean
  fun now_ms order amount ↦
    { id := order.val, key := Shop.chargeKey order.val,
      work := { order := order.val, amount := amount, placed_ms := now_ms }, due_ms := now_ms,
      status := Lanes.Db.Jobs.Status.pending, attempts := 0, lease := 0, created_at_ms := now_ms }
  ```
- `Shop.placedEntry`: The entry `placeOrder` records under an idempotency key used at `now_ms`.
  ```lean
  fun key order amount now_ms ↦
    { key := key, requestHash := Shop.placeHash order amount,
      answer := Shop.placed.payload.encode true, created_at_ms := now_ms }
  ```
- `Shop.refusedEntry`: The entry `placeOrder` records under a key whose order was placed already.
  ```lean
  fun key order amount now_ms ↦
    have __src := Shop.placedEntry key order amount now_ms;
    { key := __src.key, requestHash := __src.requestHash, answer := Shop.placed.payload.encode false,
      created_at_ms := __src.created_at_ms }
  ```
- `Shop.AllKeyed`: Every row in `ShopDb.charges` is stored under its own `r.id`, and every decoded job is under its order's key, runs once, and carries its own order/table id.
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.chargesCodec.KeyType) (r : Shop.ShopDb.chargesCodec.RowType),
      db.charges.get id = some r →
        r.id = id ∧
          ∀ (j : Lanes.Db.Jobs.Job Shop.Charge),
            Shop.charges.decodeJobRow r = some j → Shop.Keyed j ∧ j.id = id ∧ j.work.order = id
  ```
- `Shop.OrdersKeyed`: Every order in `ShopDb.orders` is stored under its own `o.id`.
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      db.orders.get id = some o → o.id = id
  ```
- `Shop.Keyed`: The job is under its order's key, and runs once.
  ```lean
  fun j ↦ j.key = Shop.chargeKey j.work.order ∧ j.every_ms = 0
  ```

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- SQLite's binding
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- The HTTP client adapter's handler
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- The PostgreSQL client's IO
- The typed store's driver
- SQLite as a store
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
