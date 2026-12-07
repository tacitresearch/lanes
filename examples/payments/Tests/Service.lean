import Lanes
import Lanes.Check
import Lanes.Testing
import Shop.Jobs
import Proofs.Stripe

/-!
# The shop in the service model (`Check.Service.model`)

The shop's own transactions (`placeOrder`, `webhookTxn`, `onChargeFinished`) and two lease
workers (`Lanes/Db/Lease.lean`) on its `charges` table, beside the payment service behind
idempotency keys (`Effects.service`): an order is charged at most once, whichever worker attempts
it, however often, and whatever crashes or is not answered.
-/

namespace Shop.ServiceTests

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check Shop

def config : Shop.Config :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50 }

def lease : Lease.Config Stripe.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, finish_retries_max := 1, classify }

inductive Start where
  | place (key : String) (order amount : Int64)
  | hook (w : Webhook)
  | worker (x : Lease.Of Charge)
  deriving DecidableEq, Hashable, Repr

inductive Result where
  | placed (outcome : Db.Outcome ShopError Reply)
  | noted
  | worker (result : Lease.Result Charge)
  deriving DecidableEq, Hashable, Repr

abbrev Held := Effects.Model Jobs.Run IntentId Payments.Status Charge
abbrev Event := Effects.Report IntentId Payments.Status Charge
abbrev St := Service.State Start ShopDb Stripe.Answer Result Held

instance : BEq St := instBEqOfDecidableEq

/-- What the outside may say and which faults a check has. -/
structure Faults where
  name : String
  service : Service.Faults := {}
  refusals : List Stripe.Answer := []
  statuses : List Payments.Status := [.succeeded]
  places : List Start := [.place "k" 0 5]

def service : Lanes.Model.Rpc.Server Held (Idempotent.Keyed Jobs.Run Charge) Stripe.Answer Event :=
  (Effects.service Payments.lifecycle 1).read Stripe.Answer.modelled

def fresh (d : Held) : IntentId := s!"pi_{d.inner.inner.things.length + 7}"

def app (f : Faults) : Service.App Start ShopDb ShopError (Lease.Call Charge) Stripe.Answer Result Held Event where
  task
    | .place key order amount => .txn (placeOrder key order amount) fun o => .done (.placed o)
    | .hook w => .txn (webhookTxn w) fun _ => .done .noted
    | .worker x =>
      (Lease.program charges ShopDb.chargesRef lease (onChargeFinished config) x.2).map .worker
  follow
    | .worker x, .worker result => (Lease.follow result).map fun start => .worker (x.1, start)
    | .worker _, .placed _ | .worker _, .noted | .place .., _ | .hook _, _ => []
  keep
    | .place .. => true
    | .hook _ | .worker _ => false
  db := ShopDb.empty
  todo := f.places
  recur db now_ms inFlight :=
    if Lease.due charges ShopDb.chargesRef db now_ms then
      (Lease.rounds 2 config.jobs (inFlight.filterMap fun
        | .worker x => some x
        | .place .. | .hook _ => none)).map .worker
    else []
  outside := Lease.keyed service
  answers d _ := .made (fresh d) .processing :: f.refusals
  events d :=
    (d.inner.inner.things.flatMap fun t =>
      f.statuses.map fun st => (⟨t.id, st, t.params⟩, [.hook ⟨t.id, st, t.params⟩]))
    ++ d.inner.inner.unseen.map fun (_, p) =>
      (⟨fresh d, .succeeded, p⟩, [.hook ⟨fresh d, .succeeded, p⟩])
  clock := Lease.wake charges ShopDb.chargesRef
  faults := f.service

def orders (s : St) : List Order := s.db.orders.entries.map (·.2)
def jobs (s : St) : List (Job Charge) := Lease.jobs charges ShopDb.chargesRef s.db
def things (s : St) := s.outside.inner.inner.things

def view (s : St) : Lease.View Charge (Payments.Answer IntentId) where
  jobs := jobs s
  attempts := s.tasks.filterMap fun r => match r.start with
    | .worker (_, .attempt job) => some job
    | .worker (_, .round _) | .place .. | .hook _ => none
  slots := s.outside.slots

def paid (s : St) (order : Int64 := 0) : Bool :=
  (orders s).any fun o => o.id == order && o.status == Status.paid

def claims : List (Check.Property St) :=
  Lease.invariants view ++
  [ .always "no order is charged twice" fun s =>
      (orders s).all fun o => (s.outside.slots.filter (·.request.order == o.id)).length ≤ 1,
    .always "every order has its charge job" fun s =>
      (orders s).all fun o => (jobs s).any fun j => j.id == o.id && j.work.order == o.id,
    .always "an order paid has a payment that succeeded" fun s =>
      (orders s).all fun o => o.status != Status.paid || (things s).any fun t =>
        t.params.order == o.id && t.state == .succeeded ]

def witnesses (f : Faults) : List (Check.Property St) :=
  [ .sometimes "an order is paid" (paid ·),
    .sometimes "the charge is done, and its key saved on the order" fun s =>
      (jobs s).any (·.status == .done) && (orders s).any (·.stripeChargeId.isSome) ]
  ++ (if f.service.crashes > 0 || f.service.callUnknowns > 0 then
    [.sometimes "a second attempt calls under the first one's key, and no second payment is made"
      fun s => s.nextCall == 2 && s.outside.slots.length == 1 && (things s).length == 1]
  else [])
  ++ (if f.service.storeUnknowns > 0 then
    [.sometimes "a call to the store is not answered, and commits late" fun s =>
      s.faults.storeUnknowns == 0 && s.lost.isEmpty && paid s]
  else [])
  ++ (if f.refusals.isEmpty then [] else
    [.sometimes "a charge is failed by a rejection" fun s =>
      (jobs s).any fun j => j.status == .failed && j.note == "401 "])
  ++ (if f.places.length > 1 then
    [.sometimes "an order placed twice under its key is answered placed twice, with one charge job"
      fun s => (s.results.filter (·.2 == .placed (.ok .placed))).length == 2 && (jobs s).length == 1]
  else [])

def check (f : Faults) :=
  Check.search (Service.model (app f)) (claims ++ witnesses f) {} Service.Label.kind

def crashing : Faults :=
  { name := "with a crash and an attempt not answered", service := { crashes := 1, callUnknowns := 1 } }

def storeLosing : Faults :=
  { name := "with a call to the store not answered", service := { storeUnknowns := 1 } }

def refusing : Faults := { name := "with a rejection", refusals := [.rejected 401 ""] }

def placedTwice : Faults :=
  { name := "with the order placed twice", places := [.place "k" 0 5, .place "k" 0 5] }

def small : List Faults := [crashing, storeLosing, refusing]

def large : List Faults :=
  [ { name := "with a crash, a rejection, and calls to the store and an attempt failed and not answered"
      service := { crashes := 1, storeFails := 1, storeUnknowns := 1, callUnknowns := 1 }
      refusals := [.rejected 401 ""] },
    placedTwice ]

def results (fs : List Faults := small) : List Lanes.Testing.Result :=
  fs.map fun f =>
    let report := check f
    .check s!"payments in the service model: no order is charged twice by two lease workers, {f.name}"
      report (report.renderModel (fun _ => "") reprStr)

end Shop.ServiceTests
