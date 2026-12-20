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
- `Shop.placeOrder`: commits by `Shop.placeOrder_places`, `Shop.placeOrder_refuses`
- `Shop.webhookTxn`: commits by `Shop.webhookTxn_pays`, `Shop.webhookTxn_declines`

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
Cache policies describe the mounted routes. Credentials or the response can restrict storage further.
- `Shop.Web.router` (`Shop/Web.lean`)
  - POST `/orders` (`placeOrder`): anonymous, CSRF check off, cache headers left to handler
  - GET `/orders/:int64` (`orderStatus`): anonymous, cache headers left to handler
  - POST `/stripe/webhook` (`stripeWebhook`): anonymous, CSRF check off, cache headers left to handler
  - Auth scheme in `Shop.Web.subRouter`: none (no request is logged in)
  - Process memory: none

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
          ∀ (order : Shop.OrderId),
            (List.filter (fun x ↦ x.request.order == order) s.outside.slots).length ≤ 1
  ```
- `Shop.shopInv_always`: **Every order is charged.** Every raw database the store reaches, running as SQL any transaction the shop writes (`writes`: its commands, its charge worker's and its pruner's) with retries, aborts, commits not answered and crashes, stores a `ShopDb` satisfying `ShopInv`.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).Always Shop.ShopInv
  ```
- `Shop.pruneTasks_preserve`: **Pruning keeps every order charged**: each transaction of `Shop.pruneTasks` keeps `ShopInv`, whatever its cutoff.
  ```lean
  ∀ (config : Shop.Config) (t : Lanes.Db.PruneTask Shop.ShopDb Shop.ShopError),
    t ∈ Shop.pruneTasks config → t.Preserves Shop.ShopInv
  ```
- `Shop.cmd_preserves`: Every router command preserves `ShopInv`.
  ```lean
  Lanes.Db.DbM.CmdPreserves (fun {R} ↦ Shop.cmdHandler.run) Shop.ShopInv
  ```
- `Shop.writes_preserves`: Each component of `Shop.writes` keeps `ShopInv`: the router's commands, the charge worker, and the prune task.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).Preserves Shop.ShopInv
  ```
- `Shop.writes_stepPreserves_paid`: Each component of `Shop.writes` keeps `.paid` orders and their amounts monotonic (`PaidMonotonic`) from every stored `ShopInv` state.
  ```lean
  ∀ (config : Shop.Config), (Shop.writes config).StepPreservesStored Shop.ShopInv Shop.PaidMonotonic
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
            ∀ {id : Shop.OrderId} {o : Shop.Order},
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
    Lanes.Db.Lease.Safe Shop.ShopInv Shop.ShopDb.chargesQueue (Shop.cmdHandler.run cmd)
  ```
- `Shop.route_noCalls`: Whatever the request, its task commits only the shop's router commands (`Cmd`) and calls nothing outside.
  ```lean
  ∀ {R : Type} (config : Shop.Config) (observe : Lanes.Http.Response → R)
    (request : Lanes.Http.Request),
    Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (Shop.route config observe request)
  ```
- `Shop.classify_fatal`: A charge is failed at once only when Stripe rejected it, with a status other than `429`: never after a repeat refused or an answer that leaves the payment uncertain. Its note is the status and Stripe's code.
  ```lean
  ∀ {a : Shop.Stripe.Answer} {why : String},
    Shop.classify a = Lanes.Db.Jobs.Verdict.fatal why →
      ∃ status code,
        a = Shop.Stripe.Answer.rejected status code ∧
          status ≠ 429 ∧ why = Shop.Stripe.note status code
  ```
- `Shop.classify_rejected`: A rejection other than a `429` fails the charge at once.
  ```lean
  ∀ (status : Nat) (code : Option String),
    status ≠ 429 →
      Shop.classify (Shop.Stripe.Answer.rejected status code) =
        Lanes.Db.Jobs.Verdict.fatal (Shop.Stripe.note status code)
  ```
- `Shop.hook?_create`: A webhook about the payment this shop made for a charge names that charge: the order and when it was placed by the payment's metadata, the amount by the payment's.
  ```lean
  ∀ (config : Shop.Config) (c : Shop.Charge) (intent : Shop.Stripe.IntentId)
    (status : Shop.Stripe.Status),
    config.hook?
        { intent := intent, status := status, amount := (config.create c).amount,
          metadata := (config.create c).metadata } =
      some { intent := intent, status := status, charge := c }
  ```
- `Shop.hook?_other`: A webhook about a payment another shop of the account made says nothing to this one.
  ```lean
  ∀ (config other : Shop.Config),
    other.name ≠ config.name →
      ∀ (c : Shop.Charge) (intent : Shop.Stripe.IntentId) (status : Shop.Stripe.Status),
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
        w.intent = e.intent ∧ w.status = e.status ∧ Shop.Amount.ofNat? e.amount = some w.charge.amount
  ```
- `Shop.settle_amount`: A webhook changes an order only of its payment's amount, and keeps its id and amount unchanged.
  ```lean
  ∀ {o o' : Shop.Order} {amount : Shop.Amount} {status : Shop.Stripe.Status}
    {intent : Shop.Stripe.IntentId},
    Shop.settle o amount status intent = some o' →
      o.amount = amount ∧ o'.id = o.id ∧ o'.amount = o.amount
  ```
- `Shop.first_keeps`: **The first state keeps the invariant**: no order, no charge.
  ```lean
  Shop.ShopInv Shop.ShopDb.empty
  ```
- `Shop.placeOrder_idempotent`: Replaying `placeOrder` under the same idempotency key and `(order, amount)` on the database the first commit left (`db'`) returns the recorded answer without mutating it. Only that immediate replay is covered: a replay after other commits, even with the key's row unchanged, is not.
  ```lean
  ∀ (key : Lanes.Db.IdempotencyKeys.Key) (order : Shop.OrderId) (amount : Shop.Amount)
    (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shop.ShopDb}
    {r : Shop.Placed},
    Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db = Except.ok (r, db', i') →
      Lanes.Db.DbM.run (Shop.placeOrder key order amount) m' ids' i₂ db' = Except.ok (r, db', i₂)
  ```
- `Shop.placeOrder_payload_mismatch`: Reusing an `Idempotency-Key` with a different `(order', amount')` whose `placeHash` differs aborts with `ShopError.keyPayloadMismatch key`.
  ```lean
  ∀ (key : Lanes.Db.IdempotencyKeys.Key) (order order' : Shop.OrderId) (amount amount' : Shop.Amount),
    Shop.placeHash order' amount' ≠ Shop.placeHash order amount →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shop.ShopDb}
        {r : Shop.Placed},
        Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db = Except.ok (r, db', i') →
          Lanes.Db.DbM.run (Shop.placeOrder key order' amount') m' ids' i₂ db' =
            Except.error (Shop.ShopError.keyPayloadMismatch key)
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
              fun s ↦ Lanes.Db.Lease.fits Shop.ShopDb.chargesQueue s.db).Invariant
          fun s ↦
          Lanes.Db.Lease.OneLease (Lanes.Db.Lease.World.view Shop.ShopDb.chargesQueue s) = true ∧
            Lanes.Db.Lease.LeasesApart (Lanes.Db.Lease.World.view Shop.ShopDb.chargesQueue s) = true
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
          fun s ↦
          Lanes.Db.Lease.DoneAnswered (Lanes.Db.Lease.World.view Shop.ShopDb.chargesQueue s) = true
  ```
- `Shop.request_leaseKeeps`: A command a request issues keeps the charges' ids, their keys apart and every lease.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → Shop.ShopDb.chargesQueue.LeaseKeeps t
  ```
- `Shop.request_keeps`: A command a request issues keeps every job of the charges table, and records none done.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → Shop.ShopDb.chargesQueue.Keeps t ∧ Shop.ShopDb.chargesQueue.KeepsDone t
  ```
- `Shop.onChargeAnswered_fenced`: Lease-fencing of `onChargeAnswered`: when `Queue.finishWith` on `ShopDb.chargesQueue` returns `false` (for example on a stale lease), `Lease.finish` with `onChargeAnswered` commits `(false, db₁, i₁)` without modifying `orders` (`db₁.orders = db.orders`).
  ```lean
  ∀ (config : Shop.Config) (job : Lanes.Db.Jobs.Job Shop.Charge) (verdict : Lanes.Db.Jobs.Verdict)
    (intent : Shop.Stripe.IntentId) (st : Shop.Stripe.Status) {m : Lanes.Moment} {ids : Nat → Int64}
    {i i₁ : Nat} {db db₁ : Shop.ShopDb},
    Lanes.Db.DbM.run
          (Shop.ShopDb.chargesQueue.finishWith config.jobs (Shop.chargeWorker config).onEnd job.id
            job.lease (Int64.ofNat m.now_ms) verdict)
          m ids i db =
        Except.ok (false, db₁, i₁) →
      Lanes.Db.DbM.run
            (Lanes.Db.Lease.finish Shop.ShopDb.chargesQueue config.jobs
              (Shop.chargeWorker config).onEnd job verdict (some (Shop.Stripe.Answer.made intent st))
              Shop.onChargeAnswered)
            m ids i db =
          Except.ok (false, db₁, i₁) ∧
        db₁.orders = db.orders
  ```
- `Shop.onChargeAnswered_leases`: Recording Stripe's answer on the order keeps every lease and its bound, and records no job done.
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (a : Shop.Stripe.Answer) (v : Lanes.Db.Jobs.Verdict),
    Shop.ShopDb.chargesQueue.LeaseKeeps (Shop.onChargeAnswered j a v) ∧
      Shop.ShopDb.chargesQueue.KeepsDone (Shop.onChargeAnswered j a v) ∧
        Shop.ShopDb.chargesQueue.BoundKeeps (Shop.onChargeAnswered j a v)
  ```
- `Shop.stripe_records`: The payment service records each answer the shop's `classify` reads as `ok`: a payment made, never a repeat refused.
  ```lean
  ∀ (config : Shop.Config) (maxDeliveries : Nat),
    Lanes.Db.Lease.Records (Shop.stripe maxDeliveries) fun a ↦
      decide (config.lease.classify a = Lanes.Db.Jobs.Verdict.ok)
  ```
- `Shop.shopInv_served`: **`ShopInv` holds across `Check.Service.ofApp` (`Shop.shopInv_served`)**: HTTP requests through `Web.router`, the `Shop.writes` charge worker, and the `Shop.pruneTasks` pruner preserve `ShopInv` under arbitrary interleavings, crashes, store failures, and late `COMMIT`s.
  ```lean
  ∀ {R D OE : Type} (config : Shop.Config) (initDb : Shop.ShopDb) (requests : List Lanes.Http.Request)
    (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Shop.ShopDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Shop.writes config) Empty)
          (Lanes.Check.Service.AppReply (Shop.writes config) Empty) OE)
        Shop.shopInv_served._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Shop.writes config) Empty)) fun x x_1 ↦
        []),
    Shop.ShopInv initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Shop.writes config) (Shop.Web.router config) initDb requests
                observe scenario outside answers Lanes.Mem.none)).toSpec.Invariant
        fun s ↦ Shop.ShopInv s.db
  ```
- `Shop.onChargeAnswered_saves`: **A payment made is saved on its order.** When Stripe answers a charge with a payment made and the charge's order is stored under its id, `onChargeAnswered` commits, saves the PaymentIntent's id on that order, and leaves every other order and every other table as it was.
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (intent : Shop.Stripe.IntentId) (st : Shop.Stripe.Status)
    (v : Lanes.Db.Jobs.Verdict) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.orders.get j.work.order = some o →
      o.id = j.work.order →
        Lanes.Db.DbM.wpTotal (Shop.onChargeAnswered j (Shop.Stripe.Answer.made intent st) v)
          (fun x db' ↦
            db'.orders.get j.work.order =
                some
                  { id := o.id, amount := o.amount, status := o.status,
                    stripeChargeId := some intent } ∧
              (∀ (k : Shop.OrderId), k ≠ j.work.order → db'.orders.get k = db.orders.get k) ∧
                db'.charges = db.charges ∧ db'.placed = db.placed)
          m db
  ```
- `Shop.webhookTxn_pays`: **A payment succeeded pays its order.** When a webhook says the payment of an order's amount succeeded, the order is stored under its id and is not paid yet, `webhookTxn` commits, stores the order paid with the PaymentIntent's id, and leaves every other order and every other table as it was.
  ```lean
  ∀ (w : Shop.Webhook) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.orders.get w.charge.order = some o →
      o.id = w.charge.order →
        o.amount = w.charge.amount →
          w.status = Shop.Stripe.Status.succeeded →
            o.status ≠ Shop.Status.paid →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun x db' ↦
                  db'.orders.get w.charge.order =
                      some
                        { id := o.id, amount := o.amount, status := Shop.Status.paid,
                          stripeChargeId := some w.intent } ∧
                    (∀ (k : Shop.OrderId), k ≠ w.charge.order → db'.orders.get k = db.orders.get k) ∧
                      db'.charges = db.charges ∧ db'.placed = db.placed)
                m db
  ```
- `Shop.placeOrder_places`: **An order placed is stored with its charge and its key.** Under a key not used yet, for an order not placed yet whose charge the outbox can take (no row at its id or under its key), `placeOrder` commits, answers `placed`, and stores the order, its pending charge and the key's entry, leaving every other row of the three tables as it was.
  ```lean
  ∀ (key : Lanes.Db.IdempotencyKeys.Key) (order : Shop.OrderId) (amount : Shop.Amount)
    {m : Lanes.Moment} {db : Shop.ShopDb},
    db.placed.get key.val = none →
      db.orders.get order = none →
        db.charges.get order.val = none →
          Shop.ShopDb.chargesRef.clashes db.charges
                (Shop.ShopDb.chargesQueue.encodeJobRow
                  (Shop.placedCharge (Int64.ofNat m.now_ms) order amount)) =
              false →
            Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
              (fun r db' ↦
                r = Shop.Placed.placed ∧
                  db'.orders.get order =
                      some { id := order, amount := amount, status := Shop.Status.placed } ∧
                    (∀ (k : Shop.OrderId), k ≠ order → db'.orders.get k = db.orders.get k) ∧
                      db'.charges.get order.val =
                          some
                            (Shop.ShopDb.chargesQueue.encodeJobRow
                              (Shop.placedCharge (Int64.ofNat m.now_ms) order amount)) ∧
                        (∀ (k : Int64), k ≠ order.val → db'.charges.get k = db.charges.get k) ∧
                          db'.placed.get key.val =
                              some (Shop.placedEntry key order amount (Int64.ofNat m.now_ms)) ∧
                            ∀ (k : String), k ≠ key.val → db'.placed.get k = db.placed.get k)
              m db
  ```
- `Shop.Expiry.charged_at_most_once`: **An order is charged at most once beside a Stripe whose keys expire.** While `key_ms` and twice the skew of the clocks are within the lifetime of Stripe's keys, in every state the worker's attempts reach beside Stripe, whichever steps are offered: Stripe has made at most one payment for each order, whenever its clock moves, whatever the shop's clocks read within `skew` of it, and whichever keys it forgets after their lifetime.
  ```lean
  ∀ (config : Shop.Config) (skew : Nat),
    ↑config.key_ms + 2 * skew ≤ Shop.Stripe.keyLifetime_ms →
      ∀ (offer : Shop.Expiry.World → List Shop.Expiry.Step),
        (Shop.Expiry.machine config.send skew offer).toSpec.Invariant fun s ↦
          ∀ (order : Shop.OrderId), (Shop.Expiry.payments s order).length ≤ 1
  ```
- `Shop.Expiry.attempt_charges`: **An attempt within its key's time makes the payment.** For a charge placed that Stripe has no key of, an attempt decided within `skew` of Stripe's clock and within `key_ms` of the charge's stamp is a step, and after it Stripe has the charge's key, taken now and kept.
  ```lean
  ∀ (config : Shop.Config) (skew : Nat) {s : Shop.Expiry.World} {c : Shop.Charge} {read_ms : Nat},
    c ∈ s.placed →
      Shop.Expiry.near skew read_ms s.now_ms = true →
        read_ms < c.placed_ms.toNatClampNeg + ↑config.key_ms →
          (∀ (k : Lanes.Outside.Idempotent.Timed.Key String Shop.Charge),
              k ∈ s.keys → k.key ≠ (Shop.Expiry.call c).run.key config.name.toKeyName) →
            Shop.Expiry.step config.send skew s
                (Lanes.Outside.Idempotent.Timed.Step.attempt c read_ms) =
              some
                { now_ms := s.now_ms, placed := s.placed,
                  keys :=
                    { key := (Shop.Expiry.call c).run.key config.name.toKeyName, work := c,
                        at_ms := s.now_ms, kept := true } ::
                      s.keys,
                  unsent := s.unsent }
  ```
- `Shop.Expiry.send_within`: **Within its key's time an attempt is sent**, under the key of its run.
  ```lean
  ∀ (config : Shop.Config) (call : Lanes.Db.Lease.Call Shop.Charge) {now_ms : Nat},
    now_ms < call.work.placed_ms.toNatClampNeg + ↑config.key_ms →
      config.send call now_ms =
        Shop.Send.send (call.run.key config.name.toKeyName) (config.create call.work)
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
    db.orders.get w.charge.order = some o →
      o.id = w.charge.order →
        o.amount = w.charge.amount →
          w.status = Shop.Stripe.Status.requiresPaymentMethod →
            o.status = Shop.Status.placed →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun x db' ↦
                  db'.orders.get w.charge.order =
                      some
                        { id := o.id, amount := o.amount, status := Shop.Status.declined,
                          stripeChargeId := some w.intent } ∧
                    (∀ (k : Shop.OrderId), k ≠ w.charge.order → db'.orders.get k = db.orders.get k) ∧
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
                  k.kept = true ∧ k.key = (Shop.Expiry.call c).run.key config.name.toKeyName
  ```
- `Shop.placeOrder_refuses`: **An order placed already is refused under a new key.** Under a key not used yet, for an order that is stored, `placeOrder` commits, answers `refused`, and records the key with that answer, leaving the orders, the charges and every other key as they were.
  ```lean
  ∀ (key : Lanes.Db.IdempotencyKeys.Key) (order : Shop.OrderId) (amount : Shop.Amount)
    {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    db.placed.get key.val = none →
      db.orders.get order = some o →
        Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
          (fun r db' ↦
            r = Shop.Placed.refused ∧
              db'.orders = db.orders ∧
                db'.charges = db.charges ∧
                  db'.placed.get key.val =
                      some (Shop.refusedEntry key order amount (Int64.ofNat m.now_ms)) ∧
                    ∀ (k : String), k ≠ key.val → db'.placed.get k = db.placed.get k)
          m db
  ```
- `Shop.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (config : Shop.Config), Lanes.Http.Router.routesDisjoint (Shop.Web.router config) = true
  ```
- `Shop.Web.router_webhook_signed`: **A webhook is acted on only when Stripe signed it.** Whatever the request, every webhook command the router issues for it is of a request whose `Stripe-Signature` verifies with the endpoint's secret, signed within `tolerance_s` of when it arrived: a request not so signed is answered without changing an order.
  ```lean
  ∀ (config : Shop.Config) (req : Lanes.Http.Request),
    Lanes.Http.RouteM.CommandsHold (fun {β} ↦ Shop.Web.SignedHooks config req)
      (Lanes.Http.Router.decide (Shop.Web.router config) req)
  ```
- `Shop.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without a query or a transaction.
  ```lean
  ∀ (config : Shop.Config) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Shop.Web.router config) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Shop.Web.router config) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Shop.Web.router config) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response resp) ∧
            resp.status = 405
  ```
- `Shop.Web.orderStatus_shows`: **An order's status is what is stored**: the router serves `GET /orders/<order>` by the endpoint whose handler is `orderStatus` of the route's capture, and that handler, run in `Loopback` on any database, ends in a response, not a store fault, and answers the status of the order stored under its id (`StatusBody`), or `404` when there is none.
  ```lean
  ∀ (config : Shop.Config) (db : Shop.ShopDb) (order : Shop.OrderId),
    (Shop.Web.subRouter config).mountEndpoint
          (Lanes.Http.Endpoint.read "orderStatus" Shop.Web.Routes.orderStatus Lanes.Http.Access.anon
            (fun r ↦ Shop.Web.orderStatus r.captures) (some Lanes.Http.RoutePolicy.api) ⋯) ∈
        Lanes.Http.Router.endpoints (Shop.Web.router config) ∧
      have lb :=
        Lanes.Http.Loopback.ofSchema (Lanes.Http.Router.of []) (fun {β} c ↦ nomatch c) db
          (Lanes.Mem.held Lanes.Rpc.Fake.unanswered) Lanes.Mem.Kept.none;
      (lb.runProgram (Lanes.Http.HandlerM.run (Shop.Web.orderStatus order))).snd =
        Except.ok
          (match db.orders.get order with
          | some o => (Shop.Web.Said.read o.status).response
          | none => (Shop.Web.Said.refused 404 "no such order").response)
  ```

## 5. The propositions those statements name
- `Shop.IsRequest`: The transaction is a router command of the shop's (`Cmd`: an order placed or a webhook).
  ```lean
  fun {β} t ↦ ∃ cmd, t = Shop.cmdHandler.run cmd
  ```
- `Lanes.App.Writes.Always`: **`I` holds always**: every raw database the store reaches from the empty database of the schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions as SQL across commits, aborts, commits not answered and database crashes, stores a state satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by `Writes.always`.
  ```lean
  fun {S E} [Lanes.Db.DbState S] {Cmd} writes I ↦
    (Lanes.Db.DbM.Semantics.sqlSpec writes.alphabet
          (Lanes.Db.Sql.State.empty (Lanes.Db.DbState.schema S))).Invariant
      fun w ↦ ∃ s, Lanes.Db.DbState.Stores w.db s ∧ I s
  ```
- `Shop.ShopInv`: The shop's invariant: every charge row is stored under its own id with any decoded job non-recurring (`every_ms = 0`) and keyed by its order (`AllKeyed`), and every order has a matching charge (`Charged`).
  ```lean
  fun db ↦ Shop.AllKeyed db ∧ Shop.Charged db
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
    { id := order.val, key := Shop.chargeKey order,
      work := { order := order, amount := amount, placed_ms := now_ms }, due_ms := now_ms,
      status := Lanes.Db.Jobs.Status.pending, attempts := 0, lease := 0, created_at_ms := now_ms }
  ```
- `Shop.placedEntry`: The entry `placeOrder` records under an idempotency key used at `now_ms`.
  ```lean
  fun key order amount now_ms ↦
    { key := key.val, requestHash := Shop.placeHash order amount,
      answer := Shop.ShopDb.placedKeys.payload.encode Shop.Placed.placed, created_at_ms := now_ms }
  ```
- `Shop.Expiry.Inv`: What every step keeps: the charges placed, each key Stripe took, and one key at most for each order, kept or forgotten.
  ```lean
  fun config skew s ↦
    Lanes.Outside.Idempotent.Timed.Inv (Shop.Expiry.params skew) (Shop.Expiry.keyOf config) s
  ```
- `Shop.refusedEntry`: The entry `placeOrder` records under a key whose order was placed already.
  ```lean
  fun key order amount now_ms ↦
    have __src := Shop.placedEntry key order amount now_ms;
    { key := __src.key, requestHash := __src.requestHash,
      answer := Shop.ShopDb.placedKeys.payload.encode Shop.Placed.refused,
      created_at_ms := __src.created_at_ms }
  ```
- `Shop.Web.SignedHooks`: The commands a request may issue: an order placed (its key guards it), and a webhook only when Stripe signed the request. Each command is named, with no default, so a command added later is classified when it is written.
  ```lean
  fun config req x x_1 ↦
    match x, x_1 with
    | .(Shop.Placed), Shop.Cmd.place key order amount => True
    | .(Shop.Settled), Shop.Cmd.webhook w => Shop.Web.Signed config req
  ```
- `Shop.AllKeyed`: Every row of `ShopDb.charges` is stored under its own id, and every job that decodes from one is under its order's key, runs once, and has the row's id, its order's.
  ```lean
  fun db ↦
    Lanes.Db.TableMap.EveryEntry
      (fun id r ↦
        r.id = id ∧
          ∀ (j : Lanes.Db.Jobs.Job Shop.Charge),
            j ∈ Shop.ShopDb.chargesQueue.decodeJobRow r →
              Shop.Keyed j ∧ j.id = id ∧ j.work.order.val = id)
      db.charges
  ```
- `Shop.Charged`: Every order of `ShopDb.orders` has its charge in `ShopDb.charges`, under the order's id.
  ```lean
  fun db ↦
    Lanes.Db.TableMap.EveryEntry
      (fun id x ↦
        ∃ r,
          r ∈ db.charges.get id.val ∧
            ∃ j, j ∈ Shop.ShopDb.chargesQueue.decodeJobRow r ∧ j.id = id.val ∧ j.work.order = id)
      db.orders
  ```
- `Shop.Expiry.keyOf`: The idempotency key `config` assigns to a charge.
  ```lean
  fun config c ↦ (Shop.Expiry.call c).run.key config.name.toKeyName
  ```
- `Shop.Web.Signed`: Whether Stripe signed `req`: it has a `Stripe-Signature`, which names a time within `tolerance_s` of when the request arrived, and one of its `v1` signatures is the HMAC of that time and the body with the endpoint's secret.
  ```lean
  fun config req ↦
    ∃ header t signatures,
      req.header? "stripe-signature" = some header ∧
        Shop.Stripe.signatures? header = some (t, signatures) ∧
          req.arrived_ms / 1000 ≤ t + config.tolerance_s ∧
            t ≤ req.arrived_ms / 1000 + config.tolerance_s ∧
              ∃ s,
                s ∈ signatures ∧
                  s.toUTF8 = (Shop.Stripe.signature config.webhookSecret t req.body).toUTF8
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
- Shared application configuration and public GET snapshots
- The HTTP wire format
- The template macro
- SQL compilation
