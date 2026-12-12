# What is proved of `payments`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- `Shop.spec` (`Shop/Jobs.lean`): a gated theorem names it
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- `Shop.onChargeAnswered`: commits by `Shop.onChargeAnswered_saves`
- `Shop.onChargeFinished`: commits by `Shop.onChargeFinished_saves`, `Shop.onChargeFinished_keeps_id`
- `Shop.placeOrder`: commits by `Shop.placeOrder_places`, `Shop.placeOrder_refuses`
- `Shop.scheduleJob`: commits by `Shop.scheduleJob_schedules`, `Shop.scheduleJob_dedupes`
- `Shop.webhookTxn`: commits by `Shop.webhookTxn_pays`, `Shop.webhookTxn_declines`

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Shop.Web.router` (`Shop/Web.lean`)
  - POST `/orders` (`placeOrder`): no login required, CSRF check off
  - GET `/orders/:int64` (`orderStatus`): no login required
  - POST `/stripe/webhook` (`stripeWebhook`): no login required, CSRF check off
  - Auth scheme in `Shop.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Shop.charged_at_most_once`: **An order is charged at most once.** In every state `Check.Service.model` reaches of the …
  ```lean
  ∀ {F R : Type} [inst : BEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))]
    [LawfulBEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ (workers : Nat) (answers : Shop.Held → Nat → List Shop.Stripe.Answer) (todo : List F)
        (events : Shop.Held → List (Prod Shop.Event (List F))) (faults : Lanes.Check.Service.Faults)
        (maxDeliveries : Nat) (idleRounds : Bool) (tasks_max : Nat),
        (Lanes.Check.Service.model
                (Shop.service config front workers answers todo events faults maxDeliveries idleRounds
                  tasks_max)).toSpec.Invariant
          fun s ↦
          ∀ (order : Int64),
            instLENat.le
              (List.filter (fun x ↦ instLinearOrderPackageInt64✝.beq x.request.order order)
                  s.outside.slots).length
              1
  ```
- `Shop.charged_preserves`: **Every order is charged**, in every database a transaction of the shop leaves.
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000) {R : Type}
    (txn : (Shop.spec config poll_ms).Txn R) (m : Lanes.Moment) (db : Shop.ShopDb),
    Shop.ShopInv db →
      Lanes.Db.DbM.wp ((Shop.spec config poll_ms).alphabet.run txn) (fun x db' ↦ Shop.Charged db') m
        db
  ```
- `Shop.charged_store_always`: `ShopInv` holds in every database the store reaches across every sequence of the shop's …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000),
    (Lanes.Db.DbM.Semantics.spec (Shop.spec config poll_ms).alphabet Shop.ShopDb.empty).Invariant
      fun w ↦ Shop.ShopInv w.db
  ```
- `Shop.charged_sql_always`: Every raw database the store reaches, running every transaction of the shop as SQL, stores a …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000),
    (Lanes.Db.DbM.Semantics.sqlSpec (Shop.spec config poll_ms).alphabet
          (Lanes.Db.Sql.State.empty Shop.ShopDb.schema)).Invariant
      fun w ↦ Exists fun db ↦ And (Shop.instDbStateShopDb.Stores w.db db) (Shop.ShopInv db)
  ```
- `Shop.pruneTasks_preserve`: **Pruning keeps every order charged**: each transaction of `Shop.pruneTasks` keeps `ShopInv`, …
  ```lean
  ∀ (config : Shop.Config) (t : Lanes.Db.PruneTask Shop.ShopDb Shop.ShopError),
    List.instMembership.mem (Shop.pruneTasks config) t → t.Preserves Shop.ShopInv
  ```
- `Shop.spec_preserves`: Each component of `Shop.spec` keeps `ShopInv`: the router's commands, both workers, and …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000),
    (Shop.spec config poll_ms).Preserves Shop.ShopInv
  ```
- `Shop.spec_stepPreserves_paid`: Each component of `Shop.spec` keeps `.paid` orders and their amounts monotonic …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000),
    (Shop.spec config poll_ms).StepPreserves Shop.ShopInv Shop.PaidMonotonic
  ```
- `Shop.paid_step_sql`: Every single SQL store step of the shop satisfies `PaidMonotonic` between its pre- and …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000),
    (Lanes.Db.DbM.Semantics.sqlSpec (Shop.spec config poll_ms).alphabet
          (Lanes.Db.Sql.State.empty Shop.ShopDb.schema)).StepInvariant
      fun raw raw' ↦
      Exists fun db ↦
        Exists fun db' ↦
          And (Shop.instDbStateShopDb.Stores raw.db db)
            (And (Shop.instDbStateShopDb.Stores raw'.db db')
              (And (Shop.ShopInv db) (And (Shop.ShopInv db') (Shop.PaidMonotonic db db'))))
  ```
- `Shop.paid_monotonic_sql`: Across any multi-step SQL history of commits and crashes from any reachable raw database …
  ```lean
  ∀ (config : Shop.Config) (poll_ms : optParam Nat 1000)
    {raw raw' : Lanes.Db.DbM.Semantics.Snapshot Lanes.Db.Sql.State}
    {ls : List (Lanes.Db.DbM.Semantics.Event (Shop.spec config poll_ms).Txn)},
    (Lanes.Db.DbM.Semantics.sqlSpec (Shop.spec config poll_ms).alphabet
            (Lanes.Db.Sql.State.empty Shop.ShopDb.schema)).MTr
        raw ls raw' →
      ∀ {db : Shop.ShopDb},
        Shop.instDbStateShopDb.Stores raw.db db →
          Shop.ShopInv db →
            ∀ {id : Int64} {o : Shop.Order},
              Eq (db.orders.get id) (Option.some o) →
                Eq o.status Shop.Status.paid →
                  Exists fun db' ↦
                    And (Shop.instDbStateShopDb.Stores raw'.db db')
                      (And (Shop.ShopInv db')
                        (Exists fun o' ↦
                          And (Eq (db'.orders.get id) (Option.some o'))
                            (And (Eq o'.status Shop.Status.paid) (Eq o'.amount o.amount))))
  ```
- `Shop.scheduleWorker_preserves`: Every recurring schedule worker command preserves `ShopInv`.
  ```lean
  ∀ (config : Shop.Config),
    Lanes.Db.DbM.CmdPreserves
      (fun {R} ↦
        (Lanes.Db.Lease.cmdHandler Shop.schedules config.jobs fun x ↦
            Lanes.Db.DbM.instMonad.pure Unit.unit).run)
      Shop.ShopInv
  ```
- `Shop.cmdHandler_safe`: A router command of the shop is `Lease.Safe`: it keeps `ShopInv` and every job of the charges …
  ```lean
  ∀ {R : Type} (cmd : Shop.Cmd R),
    Lanes.Db.Lease.Safe Shop.ShopInv Shop.charges (Shop.cmdHandler.run cmd)
  ```
- `Shop.route_noCalls`: Whatever the request, its task commits only the shop's router commands (`Cmd`) and calls …
  ```lean
  ∀ {R : Type} (config : Shop.Config) (settings : Shop.Web.Settings)
    (observe : Lanes.Http.Response → R) (request : Lanes.Http.Request),
    Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t)
      (Shop.route config settings observe request)
  ```
- `Shop.classify_fatal`: A charge is failed at once only when Stripe rejected it, with a status other than `429`: …
  ```lean
  ∀ {a : Shop.Stripe.Answer} {why : String},
    Eq (Shop.classify a) (Lanes.Db.Jobs.Verdict.fatal why) →
      Exists fun status ↦
        Exists fun code ↦
          And (Eq a (Shop.Stripe.Answer.rejected status code))
            (And (Ne status 429)
              (Eq why
                (instHAppendOfAppend.hAppend
                  (instHAppendOfAppend.hAppend (instToStringNat.toString status)
                    (instToStringString.toString " "))
                  (instToStringString.toString code))))
  ```
- `Shop.classify_rejected`: A rejection other than a `429` fails the charge at once.
  ```lean
  ∀ (status : Nat) (code : String),
    Ne status 429 →
      Eq (Shop.classify (Shop.Stripe.Answer.rejected status code))
        (Lanes.Db.Jobs.Verdict.fatal
          (instHAppendOfAppend.hAppend
            (instHAppendOfAppend.hAppend (instToStringNat.toString status)
              (instToStringString.toString " "))
            (instToStringString.toString code)))
  ```
- `Shop.hook?_create`: A webhook about the payment this shop made for a charge names that charge: the order and …
  ```lean
  ∀ (config : Shop.Config) (c : Shop.Charge),
    instLEInt64.le 0 c.amount →
      ∀ (intent : String) (status : Shop.Payments.Status),
        Eq
          (config.hook?
            { intent := intent, status := status, amount := (config.create c).amount,
              metadata := (config.create c).metadata })
          (Option.some { id := intent, state := status, params := c })
  ```
- `Shop.hook?_other`: A webhook about a payment another shop of the account made says nothing to this one.
  ```lean
  ∀ (config other : Shop.Config),
    Ne other.name config.name →
      ∀ (c : Shop.Charge) (intent : String) (status : Shop.Payments.Status),
        Eq
          (config.hook?
            { intent := intent, status := status, amount := (other.create c).amount,
              metadata := (other.create c).metadata })
          Option.none
  ```
- `Shop.hook?_named`: A webhook the shop takes is about a payment that carries the shop's name.
  ```lean
  ∀ {config : Shop.Config} {e : Shop.Stripe.Event} {w : Shop.Webhook},
    Eq (config.hook? e) (Option.some w) →
      And (Eq (List.lookup "shop" e.metadata) (Option.some config.name.val))
        (And (Eq w.id e.intent)
          (And (Eq w.state e.status) (Eq w.params.amount (Int64.ofNat e.amount))))
  ```
- `Shop.settle_amount`: A webhook changes an order only of its payment's amount, and keeps its id and amount unchanged.
  ```lean
  ∀ {o o' : Shop.Order} {amount : Int64} {status : Shop.Payments.Status} {intentId : Option String},
    Eq (Shop.settle o amount status intentId) (Option.some o') →
      And (Eq o.amount amount) (And (Eq o'.id o.id) (Eq o'.amount o.amount))
  ```
- `Shop.first_keeps`: The shop's pinned migrations (`Shop.migrations`) create `ShopDb.schema` with every table empty, …
  ```lean
  And (Eq (List.foldl (fun s m ↦ m.schema s) List.nil Shop.migrations) Shop.ShopDb.schema)
    (And
      (∀ (t : Lanes.Db.Sql.Table),
        List.instMembership.mem Shop.ShopDb.schema t →
          Eq
            ((List.foldl (fun db m ↦ m.apply db) (Lanes.Db.Sql.State.empty List.nil)
                  Shop.migrations).rows
              t.name)
            List.nil)
      (Shop.ShopInv Shop.ShopDb.empty))
  ```
- `Shop.placeOrder_idempotent`: Replaying `placeOrder` under the same idempotency key and `(order, amount)` returns the …
  ```lean
  ∀ (key : String) (order amount : Int64) (m m' : Lanes.Moment) (ids ids' : Nat → Int64)
    (i i' i₂ : Nat) {db db' : Shop.ShopDb} {r : Shop.Reply},
    Eq (Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db)
        (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
      Eq (Lanes.Db.DbM.run (Shop.placeOrder key order amount) m' ids' i₂ db')
        (Except.ok { fst := r, snd := { fst := db', snd := i₂ } })
  ```
- `Shop.placeOrder_payload_mismatch`: Reusing an `Idempotency-Key` with a different `(order', amount')` whose `placeHash` differs …
  ```lean
  ∀ (key : String) (order amount order' amount' : Int64),
    Ne (Shop.placeHash order' amount') (Shop.placeHash order amount) →
      ∀ (m m' : Lanes.Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : Shop.ShopDb}
        {r : Shop.Reply},
        Eq (Lanes.Db.DbM.run (Shop.placeOrder key order amount) m ids i db)
            (Except.ok { fst := r, snd := { fst := db', snd := i' } }) →
          Eq (Lanes.Db.DbM.run (Shop.placeOrder key order' amount') m' ids' i₂ db')
            (Except.error (Shop.ShopError.keyPayloadMismatch key))
  ```
- `Shop.onChargeFinished_atomic`: Atomic `onEnd` saga rollback: if `onChargeFinished` aborts with `e`, the enclosing …
  ```lean
  ∀ (config : Shop.Config) (id lease now_ms : Int64) (v : Lanes.Db.Jobs.Verdict) (m : Lanes.Moment)
    (ids : Nat → Int64) (i : Nat) (db : Shop.ShopDb) {raw : Lanes.Db.Jobs.JobRow}
    {j : Lanes.Db.Jobs.Job Shop.Charge} {ending : Lanes.Db.Jobs.Ending Shop.Charge}
    {e : Shop.ShopError},
    Eq (db.charges.get id) (Option.some raw) →
      Eq (Shop.charges.decodeJobRow raw) (Option.some j) →
        And (Eq j.status Lanes.Db.Jobs.Status.pending) (Eq j.lease lease) →
          Eq j.id id →
            Eq
                (Shop.charges.table.admits
                  (Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)).toRow)
                Bool.true →
              Eq
                  (Shop.ShopDb.chargesRef.clashes db.charges
                    (Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)))
                  Bool.false →
                Eq (Lanes.Db.Jobs.Ending.of? (config.jobs.finished now_ms j v)) (Option.some ending) →
                  Eq
                      (Lanes.Db.DbM.run (Shop.onChargeFinished config ending) m ids i
                        { orders := db.orders,
                          charges :=
                            (db.charges.update id fun x ↦
                                Shop.charges.encodeJobRow (config.jobs.finished now_ms j v)).snd,
                          placed := db.placed, schedules := db.schedules })
                      (Except.error e) →
                    Eq
                      (Lanes.Db.DbM.run
                        (Shop.charges.finishWith config.jobs (Shop.onChargeFinished config) id lease
                          now_ms v)
                        m ids i db)
                      (Except.error e)
  ```
- `Shop.charges_oneLease`: **No two attempts in flight are of one charge under one lease.** In every state …
  ```lean
  ∀ {F R : Type} [inst : BEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))]
    [LawfulBEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ (workers : Nat) (answers : Shop.Held → Nat → List Shop.Stripe.Answer) (todo : List F)
        (events : Shop.Held → List (Prod Shop.Event (List F))) (faults : Lanes.Check.Service.Faults)
        (maxDeliveries : Nat) (idleRounds : Bool) (tasks_max : Nat),
        ((Lanes.Check.Service.model
                  (Shop.service config front workers answers todo events faults maxDeliveries
                    idleRounds tasks_max)).constrainedSpec
              fun s ↦ Lanes.Db.Lease.fits Shop.charges s.db).Invariant
          fun s ↦
          And (Eq (Lanes.Db.Lease.OneLease (Lanes.Db.Lease.World.view Shop.charges s)) Bool.true)
            (Eq (Lanes.Db.Lease.LeasesApart (Lanes.Db.Lease.World.view Shop.charges s)) Bool.true)
  ```
- `Shop.charges_doneAnswered`: **A charge recorded done had the call of its run answered.** In every state …
  ```lean
  ∀ {F R : Type} [inst : BEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))]
    [LawfulBEq (Sum F (Lanes.Db.Lease.Of Shop.Charge))] (config : Shop.Config)
    (front :
      F →
        Lanes.Db.Workflow Shop.ShopDb Shop.ShopError (Lanes.Db.Lease.Call Shop.Charge)
          Shop.Stripe.Answer R),
    (∀ (f : F), Lanes.Check.Service.NoCalls (fun {x} t ↦ Shop.IsRequest t) (front f)) →
      ∀ (workers : Nat) (answers : Shop.Held → Nat → List Shop.Stripe.Answer) (todo : List F)
        (events : Shop.Held → List (Prod Shop.Event (List F))) (faults : Lanes.Check.Service.Faults)
        (maxDeliveries : Nat) (idleRounds : Bool) (tasks_max : Nat),
        (Lanes.Check.Service.model
                (Shop.service config front workers answers todo events faults maxDeliveries idleRounds
                  tasks_max)).toSpec.Invariant
          fun s ↦
          Eq (Lanes.Db.Lease.DoneAnswered (Lanes.Db.Lease.World.view Shop.charges s)) Bool.true
  ```
- `Shop.request_leaseKeeps`: A command a request issues keeps the charges' ids, their keys apart and every lease.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → Shop.charges.LeaseKeeps t
  ```
- `Shop.request_keeps`: A command a request issues keeps every job of the charges table, and records none done.
  ```lean
  ∀ {β : Type} {t : Lanes.Db.TxnM Shop.ShopDb Shop.ShopError β},
    Shop.IsRequest t → And (Shop.charges.Keeps t) (Shop.charges.KeepsDone t)
  ```
- `Shop.onChargeFinished_leases`: Recording a charge ended keeps every lease and its bound, and records no job done.
  ```lean
  ∀ (config : Shop.Config) (e : Lanes.Db.Jobs.Ending Shop.Charge),
    And (Shop.charges.LeaseKeeps (Shop.onChargeFinished config e))
      (And (Shop.charges.KeepsDone (Shop.onChargeFinished config e))
        (Shop.charges.BoundKeeps (Shop.onChargeFinished config e)))
  ```
- `Shop.onChargeAnswered_fenced`: Lease-fencing of `onChargeAnswered`: when `charges.finishWith` returns `false` (for example on …
  ```lean
  ∀ (config : Shop.Config) (job : Lanes.Db.Jobs.Job Shop.Charge) (verdict : Lanes.Db.Jobs.Verdict)
    (intent : String) (st : Shop.Payments.Status) {m : Lanes.Moment} {ids : Nat → Int64} {i i₁ : Nat}
    {db db₁ : Shop.ShopDb},
    Eq
        (Lanes.Db.DbM.run
          (Shop.charges.finishWith config.jobs (Shop.onChargeFinished config) job.id job.lease
            (Int64.ofNat m.now_ms) verdict)
          m ids i db)
        (Except.ok { fst := Bool.false, snd := { fst := db₁, snd := i₁ } }) →
      And
        (Eq
          (Lanes.Db.DbM.run
            (Lanes.Db.Lease.finish Shop.charges config.jobs (Shop.onChargeFinished config) job verdict
              (Option.some (Shop.Stripe.Answer.made intent st)) Shop.onChargeAnswered)
            m ids i db)
          (Except.ok { fst := Bool.false, snd := { fst := db₁, snd := i₁ } }))
        (Eq db₁.orders db.orders)
  ```
- `Shop.onChargeAnswered_leases`: Recording Stripe's answer on the order keeps every lease and its bound, and records no job done.
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (a : Shop.Stripe.Answer) (v : Lanes.Db.Jobs.Verdict),
    And (Shop.charges.LeaseKeeps (Shop.onChargeAnswered j a v))
      (And (Shop.charges.KeepsDone (Shop.onChargeAnswered j a v))
        (Shop.charges.BoundKeeps (Shop.onChargeAnswered j a v)))
  ```
- `Shop.stripe_records`: The payment service records each answer the shop's `classify` reads as `ok`: a payment made, …
  ```lean
  ∀ (config : Shop.Config) (maxDeliveries : Nat),
    Lanes.Db.Lease.Records (Shop.stripe maxDeliveries) fun a ↦
      (Lanes.Db.Jobs.instDecidableEqVerdict (config.lease.classify a) Lanes.Db.Jobs.Verdict.ok).decide
        (Eq (config.lease.classify a) Lanes.Db.Jobs.Verdict.ok)
  ```
- `Shop.shopInv_ofApp`: **`ShopInv` holds across `Check.Service.ofApp` (`Shop.shopInv_ofApp`)**: HTTP requests through …
  ```lean
  ∀ {R D OE : Type} (config : Shop.Config) (settings : Shop.Web.Settings)
    (poll_ms : optParam Nat 1000) (initDb : Shop.ShopDb) (requests : List Lanes.Http.Request)
    (observe : Lanes.Http.Response → R)
    (scenario : optParam (Lanes.Check.Service.Scenario Shop.ShopDb) { })
    (outside :
      autoParam
        (Lanes.Model.Rpc.Server D (Lanes.Check.Service.AppCall (Shop.spec config poll_ms) Empty)
          (Lanes.Check.Service.AppReply (Shop.spec config poll_ms) Empty) OE)
        Shop.shopInv_ofApp._auto_1)
    (answers :
      optParam (D → Nat → List (Lanes.Check.Service.AppReply (Shop.spec config poll_ms) Empty))
        fun x x_1 ↦ List.nil),
    Shop.ShopInv initDb →
      (Lanes.Check.Service.model
              (Lanes.Check.Service.ofApp (Shop.spec config poll_ms) (Shop.Web.router config settings)
                initDb requests observe scenario outside answers)).toSpec.Invariant
        fun s ↦ Shop.ShopInv s.db
  ```
- `Shop.onChargeAnswered_saves`: **A payment made is saved on its order.** When Stripe answers a charge with a payment made …
  ```lean
  ∀ (j : Lanes.Db.Jobs.Job Shop.Charge) (intent : String) (st : Shop.Payments.Status)
    (v : Lanes.Db.Jobs.Verdict) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    Eq (db.orders.get j.work.order) (Option.some o) →
      Eq o.id j.work.order →
        Lanes.Db.DbM.wpTotal (Shop.onChargeAnswered j (Shop.Stripe.Answer.made intent st) v)
          (fun x db' ↦
            And
              (Eq (db'.orders.get j.work.order)
                (Option.some
                  { id := o.id, amount := o.amount, status := o.status,
                    stripeChargeId := Option.some intent }))
              (And (∀ (k : Int64), Ne k j.work.order → Eq (db'.orders.get k) (db.orders.get k))
                (And (Eq db'.charges db.charges)
                  (And (Eq db'.placed db.placed) (Eq db'.schedules db.schedules)))))
          m db
  ```
- `Shop.onChargeFinished_saves`: **A charge done is saved on its order.** When a charge ends done, its order is stored under …
  ```lean
  ∀ (config : Shop.Config) (j : Lanes.Db.Jobs.Job Shop.Charge) {m : Lanes.Moment} {db : Shop.ShopDb}
    {o : Shop.Order},
    Eq (db.orders.get j.work.order) (Option.some o) →
      Eq o.id j.work.order →
        Eq o.stripeChargeId Option.none →
          Lanes.Db.DbM.wpTotal (Shop.onChargeFinished config (Lanes.Db.Jobs.Ending.done j))
            (fun x db' ↦
              And
                (Eq (db'.orders.get j.work.order)
                  (Option.some
                    { id := o.id, amount := o.amount, status := o.status,
                      stripeChargeId := Option.some (Shop.Stripe.jobKey config.name j.run) }))
                (And (∀ (k : Int64), Ne k j.work.order → Eq (db'.orders.get k) (db.orders.get k))
                  (And (Eq db'.charges db.charges)
                    (And (Eq db'.placed db.placed) (Eq db'.schedules db.schedules)))))
            m db
  ```
- `Shop.webhookTxn_pays`: **A payment succeeded pays its order.** When a webhook says the payment of an order's amount …
  ```lean
  ∀ (w : Shop.Webhook) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    Eq (db.orders.get w.params.order) (Option.some o) →
      Eq o.id w.params.order →
        Eq o.amount w.params.amount →
          Eq w.state Shop.Payments.Status.succeeded →
            Ne o.status Shop.Status.paid →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun r db' ↦
                  And (Eq r Shop.Reply.noted)
                    (And
                      (Eq (db'.orders.get w.params.order)
                        (Option.some
                          { id := o.id, amount := o.amount, status := Shop.Status.paid,
                            stripeChargeId := Option.some w.id }))
                      (And
                        (∀ (k : Int64), Ne k w.params.order → Eq (db'.orders.get k) (db.orders.get k))
                        (And (Eq db'.charges db.charges)
                          (And (Eq db'.placed db.placed) (Eq db'.schedules db.schedules))))))
                m db
  ```
- `Shop.placeOrder_places`: **An order placed is stored with its charge and its key.** Under a key not used yet, for an …
  ```lean
  ∀ (key : String) (order amount : Int64) {m : Lanes.Moment} {db : Shop.ShopDb},
    Eq (db.placed.get key) Option.none →
      Eq (db.orders.get order) Option.none →
        Eq (db.charges.get order) Option.none →
          Eq (Shop.charges.fitsHeadroom (Shop.placedCharge (Int64.ofNat m.now_ms) order amount))
              Bool.true →
            Eq
                (Shop.ShopDb.chargesRef.clashes db.charges
                  (Shop.charges.encodeJobRow (Shop.placedCharge (Int64.ofNat m.now_ms) order amount)))
                Bool.false →
              Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
                (fun r db' ↦
                  And (Eq r Shop.Reply.placed)
                    (And
                      (Eq (db'.orders.get order)
                        (Option.some { id := order, amount := amount, status := Shop.Status.placed }))
                      (And (∀ (k : Int64), Ne k order → Eq (db'.orders.get k) (db.orders.get k))
                        (And
                          (Eq (db'.charges.get order)
                            (Option.some
                              (Shop.charges.encodeJobRow
                                (Shop.placedCharge (Int64.ofNat m.now_ms) order amount))))
                          (And (∀ (k : Int64), Ne k order → Eq (db'.charges.get k) (db.charges.get k))
                            (And
                              (Eq (db'.placed.get key)
                                (Option.some
                                  (Shop.placedEntry key order amount (Int64.ofNat m.now_ms))))
                              (And
                                (∀ (k : String), Ne k key → Eq (db'.placed.get k) (db.placed.get k))
                                (Eq db'.schedules db.schedules))))))))
                m db
  ```
- `Shop.scheduleJob_schedules`: **A schedule is stored under a free id.** With a positive period, no schedule stored under …
  ```lean
  ∀ (key work : String) (every_ms : Int64) {m : Lanes.Moment} {db : Shop.ShopDb},
    instLTInt64.lt 0 every_ms →
      Shop.Unscheduled db key →
        (∀ (id : Int64),
            Eq
              (Shop.schedules.fitsHeadroom
                (Shop.scheduledJob id key work every_ms (Int64.ofNat m.now_ms)))
              Bool.true) →
          Lanes.Db.DbM.wpTotalFresh (fun id db ↦ Eq (db.schedules.get id) Option.none)
            (Shop.scheduleJob key work every_ms)
            (fun r db' ↦
              And (Eq r Shop.Reply.noted)
                (And
                  (Exists fun id ↦
                    And (Eq (db.schedules.get id) Option.none)
                      (And
                        (Eq (db'.schedules.get id)
                          (Option.some
                            (Shop.schedules.encodeJobRow
                              (Shop.scheduledJob id key work every_ms (Int64.ofNat m.now_ms)))))
                        (∀ (k : Int64), Ne k id → Eq (db'.schedules.get k) (db.schedules.get k))))
                  (And (Eq db'.orders db.orders)
                    (And (Eq db'.charges db.charges) (Eq db'.placed db.placed)))))
            m db
  ```
- `Shop.Expiry.charged_at_most_once`: **An order is charged at most once beside a Stripe whose keys expire.** While `key_ms` and …
  ```lean
  ∀ (config : Shop.Config) (skew : Nat),
    instLENat.le (instHAdd.hAdd config.key_ms.val (instHMul.hMul 2 skew)) Shop.Stripe.keyLifetime_ms →
      ∀ (offer : Shop.Expiry.World → List Shop.Expiry.Step),
        (Shop.Expiry.machine config.send skew offer).toSpec.Invariant fun s ↦
          ∀ (order : Int64), instLENat.le (Shop.Expiry.payments s order).length 1
  ```
- `Shop.Expiry.attempt_charges`: **An attempt within its key's time makes the payment.** For a charge placed that Stripe has …
  ```lean
  ∀ (config : Shop.Config) (skew : Nat) {s : Shop.Expiry.World} {c : Shop.Charge} {read_ms : Nat},
    List.instMembership.mem s.placed c →
      Eq (Shop.Expiry.near skew read_ms s.now_ms) Bool.true →
        instLTNat.lt read_ms (instHAdd.hAdd c.placed_ms.toNatClampNeg config.key_ms.val) →
          (∀ (k : Shop.Expiry.Key),
              List.instMembership.mem s.keys k →
                Ne k.key (Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run)) →
            Eq (Shop.Expiry.step config.send skew s (Shop.Expiry.Step.attempt c read_ms))
              (Option.some
                { now_ms := s.now_ms, placed := s.placed,
                  keys :=
                    List.cons
                      { key := Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run, work := c,
                        at_ms := s.now_ms, kept := Bool.true }
                      s.keys,
                  unsent := s.unsent })
  ```
- `Shop.Expiry.send_within`: **Within its key's time an attempt is sent**, under the key of its run.
  ```lean
  ∀ (config : Shop.Config) (call : Lanes.Db.Lease.Call Shop.Charge) {now_ms : Nat},
    instLTNat.lt now_ms (instHAdd.hAdd call.work.placed_ms.toNatClampNeg config.key_ms.val) →
      Eq (config.send call now_ms)
        (Shop.Send.send (Shop.Stripe.jobKey config.name call.run) (config.create call.work))
  ```
- `Shop.Expiry.send_past`: **Past its key's time an attempt is given up**, with an answer that fails the charge and …
  ```lean
  ∀ (config : Shop.Config) (call : Lanes.Db.Lease.Call Shop.Charge) {now_ms : Nat},
    instLENat.le (instHAdd.hAdd call.work.placed_ms.toNatClampNeg config.key_ms.val) now_ms →
      And (Eq (config.send call now_ms) (Shop.Send.giveUp Shop.expired))
        (Eq (Shop.classify Shop.expired) (Lanes.Db.Jobs.Verdict.fatal "400 idempotency_key_expired"))
  ```
- `Shop.scheduleJob_dedupes`: **A key scheduled already is not scheduled again.** With a positive period, a schedule …
  ```lean
  ∀ (key work : String) (every_ms : Int64) {m : Lanes.Moment} {db : Shop.ShopDb} {id₀ : Int64}
    {r₀ : Lanes.Db.Jobs.JobRow},
    instLTInt64.lt 0 every_ms →
      Eq (db.schedules.get id₀) (Option.some r₀) →
        Eq r₀.id id₀ →
          Eq r₀.key key →
            (∀ (id : Int64),
                Eq
                  (Shop.schedules.fitsHeadroom
                    (Shop.scheduledJob id key work every_ms (Int64.ofNat m.now_ms)))
                  Bool.true) →
              Lanes.Db.DbM.wpTotal (Shop.scheduleJob key work every_ms)
                (fun r db' ↦ And (Eq r Shop.Reply.noted) (Eq db' db)) m db
  ```
- `Shop.webhookTxn_declines`: **A payment declined declines its order.** When a webhook says the payment of an order's …
  ```lean
  ∀ (w : Shop.Webhook) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    Eq (db.orders.get w.params.order) (Option.some o) →
      Eq o.id w.params.order →
        Eq o.amount w.params.amount →
          Eq w.state Shop.Payments.Status.requiresPaymentMethod →
            Eq o.status Shop.Status.placed →
              Lanes.Db.DbM.wpTotal (Shop.webhookTxn w)
                (fun r db' ↦
                  And (Eq r Shop.Reply.noted)
                    (And
                      (Eq (db'.orders.get w.params.order)
                        (Option.some
                          { id := o.id, amount := o.amount, status := Shop.Status.declined,
                            stripeChargeId := Option.some w.id }))
                      (And
                        (∀ (k : Int64), Ne k w.params.order → Eq (db'.orders.get k) (db.orders.get k))
                        (And (Eq db'.charges db.charges)
                          (And (Eq db'.placed db.placed) (Eq db'.schedules db.schedules))))))
                m db
  ```
- `Shop.Expiry.kept_of_sent`: A key Stripe has for the order of a charge sent within its key's time is one it still …
  ```lean
  ∀ {config : Shop.Config} {skew : Nat} {s : Shop.Expiry.World} {c : Shop.Charge} {read_ms : Nat}
    {k : Shop.Expiry.Key},
    instLENat.le (instHAdd.hAdd config.key_ms.val (instHMul.hMul 2 skew)) Shop.Stripe.keyLifetime_ms →
      Shop.Expiry.Inv config skew s →
        List.instMembership.mem s.keys k →
          List.instMembership.mem s.placed c →
            Eq k.work.order c.order →
              Eq (Shop.Expiry.near skew read_ms s.now_ms) Bool.true →
                instLTNat.lt read_ms (instHAdd.hAdd c.placed_ms.toNatClampNeg config.key_ms.val) →
                  And (Eq k.kept Bool.true)
                    (Eq k.key (Shop.Stripe.jobKey config.name (Shop.Expiry.call c).run))
  ```
- `Shop.onChargeFinished_keeps_id`: **A charge done leaves Stripe's id on its order.** When a charge ends done and its order …
  ```lean
  ∀ (config : Shop.Config) (j : Lanes.Db.Jobs.Job Shop.Charge) {m : Lanes.Moment} {db : Shop.ShopDb}
    {o : Shop.Order} {id : String},
    Eq (db.orders.get j.work.order) (Option.some o) →
      Eq o.stripeChargeId (Option.some id) →
        Lanes.Db.DbM.wpTotal (Shop.onChargeFinished config (Lanes.Db.Jobs.Ending.done j))
          (fun x db' ↦ Eq db' db) m db
  ```
- `Shop.placeOrder_refuses`: **An order placed already is refused under a new key.** Under a key not used yet, for an …
  ```lean
  ∀ (key : String) (order amount : Int64) {m : Lanes.Moment} {db : Shop.ShopDb} {o : Shop.Order},
    Eq (db.placed.get key) Option.none →
      Eq (db.orders.get order) (Option.some o) →
        Lanes.Db.DbM.wpTotal (Shop.placeOrder key order amount)
          (fun r db' ↦
            And (Eq r Shop.Reply.refused)
              (And (Eq db'.orders db.orders)
                (And (Eq db'.charges db.charges)
                  (And
                    (Eq (db'.placed.get key)
                      (Option.some (Shop.refusedEntry key order amount (Int64.ofNat m.now_ms))))
                    (And (∀ (k : String), Ne k key → Eq (db'.placed.get k) (db.placed.get k))
                      (Eq db'.schedules db.schedules))))))
          m db
  ```

## 5. The application's propositions those statements name
- `Shop.IsRequest`: The transaction is a router command of the shop's (`Cmd`: an order placed or a webhook).
  ```lean
  fun {β} t ↦ Exists fun cmd ↦ Eq t (Shop.cmdHandler.run cmd)
  ```
- `Shop.ShopInv`: Combined database invariant: every charge row is keyed by its own order id and runs once, …
  ```lean
  fun db ↦ And (Shop.AllKeyed db) (And (Shop.Charged db) (Shop.OrdersKeyed db))
  ```
- `Shop.Charged`: Every order in `ShopDb.orders` has its corresponding charge row in `ShopDb.charges`.
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      Eq (db.orders.get id) (Option.some o) →
        Exists fun r ↦
          Exists fun j ↦
            And (Eq (db.charges.get id) (Option.some r))
              (And (Eq (Shop.charges.decodeJobRow r) (Option.some j))
                (And (Eq j.id id) (Eq j.work.order id)))
  ```
- `Shop.PaidMonotonic`: Once an order reaches `.paid`, no transaction ever deletes it, changes its `.paid` status, or …
  ```lean
  fun db db' ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      Eq (db.orders.get id) (Option.some o) →
        Eq o.status Shop.Status.paid →
          Exists fun o' ↦
            And (Eq (db'.orders.get id) (Option.some o'))
              (And (Eq o'.status Shop.Status.paid) (Eq o'.amount o.amount))
  ```
- `Shop.Unscheduled`: No stored schedule is under `key`.
  ```lean
  fun db key ↦
    ∀ (id : Shop.ShopDb.schedulesCodec.KeyType) (r : Shop.ShopDb.schedulesCodec.RowType),
      Eq (db.schedules.get id) (Option.some r) → Ne r.key key
  ```
- `Shop.AllKeyed`: Every row in `ShopDb.charges` is stored under its own `r.id`, and every decoded job is under …
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.chargesCodec.KeyType) (r : Shop.ShopDb.chargesCodec.RowType),
      Eq (db.charges.get id) (Option.some r) →
        And (Eq r.id id)
          (∀ (j : Lanes.Db.Jobs.Job Shop.Charge),
            Eq (Shop.charges.decodeJobRow r) (Option.some j) →
              And (Shop.Keyed j) (And (Eq j.id id) (Eq j.work.order id)))
  ```
- `Shop.OrdersKeyed`: Every order in `ShopDb.orders` is stored under its own `o.id`.
  ```lean
  fun db ↦
    ∀ (id : Shop.ShopDb.ordersCodec.KeyType) (o : Shop.ShopDb.ordersCodec.RowType),
      Eq (db.orders.get id) (Option.some o) → Eq o.id id
  ```
- `Shop.Keyed`: The job is under its order's key, and runs once.
  ```lean
  fun j ↦ And (Eq j.key (Shop.chargeKey j.work.order)) (Eq j.every_ms 0)
  ```

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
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
- The HTTP wire format
- The template macro
- SQL compilation
- Unproved runtime and PostgreSQL state-machine modules
