/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Model
public import Lanes.Outside.Idempotent
public import Lanes.Outside.Effects.Email
public import Lanes.Core.Join

/-!
# The worker: jobs out of the table, through an adapter, and their answers back in

The worker is an actor whose step is pure: it decides, and the runtime and the adapters only
carry out what it emits (rule 3.9). At each `tick` with room for a job it lists the jobs due
(`Jobs.Req.due`), then claims jobs of the listing one at a time, each by its id in a transaction
of its own (`Jobs.Req.claim`), while it has room. Each job a committed claim gives it is an
attempt: an output `run`, which the job's adapter performs (the HTTP client, SMTP, S3, a payment
service) with the job's run as the idempotency key (`Job.run`), and whose answer, or `unknown`, comes back
as `ran`. The worker then records it (`Jobs.Req.finish`), with what `classify` makes of it.

The worker has `batch_max` places. A claim out holds one from the step that sends it, the
attempt at the job it gives takes it over, and the attempt's answer holds it until a batch
records it (`held`, `Within`). So a committed claim the worker holds always has its place: its
job is attempted, never dropped for want of room (`claimed_runs`). A claim not answered by
`claim_ms` is given up on, and the worker lists again, but the claim keeps its place until
`lease_ms` after it was sent, when the job it may have leased is due again; an answer after that
is dropped, as an attempt that outlived its lease is.

Answers are recorded in batches, one transaction for several attempts. An answer waits in the
worker (`answers`) until the batch is written (`flush`): when it holds `finish_max` answers,
when no attempt, no claim and no listing is out, so that no more can come before the next tick,
or at the next tick. One batch is out at a time (`sent`). What becomes of a batch is its result
(`again`):

- Committed: its answers are recorded, each counted or not (`Queue.finishAll`).
- A conflict, no connection, an unknown result, or no reply by `claim_ms`: it waits again and is
  written at the next tick. A second record of an answer changes nothing (`Queue.finish_once`).
- An error the store reports as permanent (`Failure.error`, `Failure.aborted`): it is dropped.
  Its jobs stay leased, and are attempted again under the same key when the lease runs out.

A worker that crashes loses the answers it holds, with the same end: their jobs wait out their
leases, as after any answer lost.

Workers on one table list the same jobs. A listing asks for `spread` times the jobs the worker
has room for, and the worker claims one part of it (`chosen`): the part moves with each listing
and starts at the worker's `salt`, a number its process drew, so two workers seldom claim the
same jobs. Of every `spread` listings in a row, one claims the earliest jobs
(`chosen_earliest`).

It keeps nothing that a restart may not lose. A claim whose answer is lost, an attempt whose
answer never comes, a `finish` that fails: the lease of the job runs out, and the next claim
takes it again, for another attempt of the same run under the same key. That is why a run is
performed at least once, and why the key is what makes it take effect at most once.

An attempt is named by its job and lease (`runPort`, and `callPort` for an adapter that takes
no idempotency key): never by a counter the worker keeps, which starts again at a restart, so
that an answer to an attempt before a restart is never taken for one after it. A call to the
store is named by the worker's count of calls, which a crash keeps, and its process's salt
(`callNumber`), so that a reply to a call before a crash or a restart answers no call after it,
unless two processes drew the same salt.

`submit` stands, in the model, for the transactions of the application, which run on the same
database at any moment; in production nothing sends it. Theorems: `Lanes/Db/WorkerSound.lean`.
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs

/-- A count of at least one. -/
abbrev Positive := { n : Nat // 0 < n }

instance (n : Nat) : OfNat Positive (n + 1) := ⟨⟨n + 1, Nat.succ_pos n⟩⟩

/-- Every limit is explicit (rule 2.6). -/
structure Config (R : Type) where
  jobs : Jobs.Config := {}
  /-- How long the adapter waits for an attempt's answer before it says `unknown`; less than
  `jobs.lease_ms`, so that a job is not due again while its attempt may still be answered. It
  bounds the adapter's own timeout and does not replace it: an attempt waits for the shorter of
  the two, so that a shorter timeout the application gave its client holds. -/
  attempt_ms : Nat := 30000
  /-- A listing, a claim or a batch of answers not answered in this long is given up on. -/
  claim_ms : Nat := 30000
  /-- The most answers one transaction records. With 1 each answer is recorded in a transaction
  of its own. -/
  finish_max : Positive := 16
  /-- A listing asks for this many times the jobs the worker has room for. -/
  spread : Positive := 4
  /-- What an answer of the adapter means. -/
  classify : R → Verdict

/-- An attempt out: its job, its lease, and when it was claimed. -/
structure Attempt where
  id : Int64
  lease : Int64
  since_ms : Int64
  deriving DecidableEq, Repr, Hashable

structure State where
  /-- The latest time a tick gave. -/
  now_ms : Int64 := 0
  /-- The latest salt a tick gave, `none` before the first tick after start or restart. -/
  salt : Option Nat := none
  /-- The listing out, if any: its call and when it was sent. -/
  listing : Option (Nat × Int64) := none
  /-- The jobs chosen from the last listing and not yet claimed. -/
  listed : List Int64 := []
  /-- The claims out, each its call and when it was sent. -/
  claims : List (Nat × Int64) := []
  running : List Attempt := []
  /-- The answers not yet sent to the store. -/
  answers : List Outcome := []
  /-- The batch of answers out, if any: its call and when it was sent. -/
  finish : Option (Nat × Int64) := none
  /-- The answers of the batch out. -/
  sent : List Outcome := []
  nextCall : Nat := 0
  /-- The listings answered. -/
  turn : Nat := 0
  deriving DecidableEq, Repr, Hashable

inductive In (Q A W R : Type) where
  /-- The wall clock's time, and a number the process drew at its start. -/
  | tick (now_ms : Int64) (salt : Nat)
  | store (reply : Db.Reply (A ⊕ Ans W))
  | ran (id lease : Int64) (reply : Rpc.Reply R)
  /-- A transaction of the application, in the model only. -/
  | submit (q : Q)
  deriving DecidableEq, Repr, Hashable

inductive Out (Q W : Type) where
  | store (call : Db.Call (Q ⊕ Req))
  /-- An attempt of `run` under lease `lease`, to be answered by `deadline_ms`. -/
  | run (run : Jobs.Run) (lease : Int64) (deadline_ms : Nat) (work : W)
  deriving DecidableEq, Repr, Hashable

variable {Q A W R : Type}

abbrev sig (Q A W R : Type) [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] :
    Signature where
  Id := Unit
  Msg _ := In Q A W R
  In := In Q A W R
  Out := Out Q W

variable [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

abbrev Eff (Q A W R : Type) [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] :=
  Effect (sig Q A W R) ()

variable (cfg : Config R)

/-- The number of the `n`th call of a process that drew `salt`. -/
def callNumber (salt n : Nat) : Nat := salt * 2 ^ 64 + n

def State.callId (s : State) : Nat := callNumber (s.salt.getD 0) s.nextCall

def call (s : State) (r : Q ⊕ Req) : State × Eff Q A W R :=
  ({ s with nextCall := s.nextCall + 1 }, .emit (.store ⟨s.callId, r⟩))

/-- Whether a lease that began at `since_ms` is still held at `now_ms`, by the worker's clock. -/
def leased (now_ms since_ms : Int64) : Bool := now_ms < since_ms + Int64.ofNat cfg.jobs.lease_ms

/-- The places taken: an attempt out, a claim out and an answer not yet recorded each hold one. -/
def held (s : State) : Nat := s.running.length + s.claims.length + s.answers.length + s.sent.length

/-- The places taken are within `batch_max`. -/
def Within (s : State) : Prop := held s ≤ cfg.jobs.batch_max

/-- The room for more jobs. -/
def free (s : State) : Nat := cfg.jobs.batch_max - held s

/-- Whether a call is out, sent less than `claim_ms` ago. -/
def waiting (out : Option (Nat × Int64)) (now_ms : Int64) : Bool :=
  match out with
  | some (_, sent) => now_ms < sent + Int64.ofNat cfg.claim_ms
  | none => false

/-- Send the answers that wait, at most `finish_max`, unless a batch is out or no tick has arrived. -/
def flush (s : State) : State × List (Eff Q A W R) :=
  if s.salt.isNone || s.finish.isSome || s.answers.isEmpty then (s, [])
  else
    let (s', e) := call s (.inr (.finish s.now_ms (s.answers.take cfg.finish_max.val)))
    ({ s' with finish := some (s.callId, s.now_ms), sent := s.answers.take cfg.finish_max.val
               answers := s.answers.drop cfg.finish_max.val }, [e])

/-- Whether the answers that wait are a batch to write now: a full one, or all that can come
before the next tick. -/
def ready (s : State) : Bool :=
  cfg.finish_max.val ≤ s.answers.length || (s.running.isEmpty && s.claims.isEmpty && s.listing.isNone)

def flushReady (s : State) : State × List (Eff Q A W R) :=
  if ready cfg s then flush cfg s else (s, [])

/-- The batch out is over, and its answers wait again. -/
def unsent (s : State) : State :=
  { s with finish := none, sent := [], answers := s.sent ++ s.answers }

/-- Whether a batch with this result may be recorded by another try. -/
def again : Db.Result (A ⊕ Ans W) → Bool
  | .failed .conflict | .failed .unavailable | .unknown => true
  | .committed _ | .failed (.aborted _) | .failed (.error _) => false

/-- The answer to the batch out. Recorded, or refused for good: the next batch goes. Else its
answers wait for the next tick. -/
def finished (s : State) (r : Db.Reply (A ⊕ Ans W)) : State × List (Eff Q A W R) :=
  if s.finish.map (·.1) = some r.id then
    if again r.result then (unsent s, []) else flushReady cfg { s with finish := none, sent := [] }
  else flushReady cfg s

/-- List the jobs due, unless a listing or a claim is out and waited for, or there is no room. -/
def list (s : State) : State × List (Eff Q A W R) :=
  if waiting cfg s.listing s.now_ms || s.claims.any (fun c => waiting cfg (some c) s.now_ms) || free cfg s = 0 then (s, [])
  else
    let (s', e) := call s (.inr (.due s.now_ms (cfg.spread.val * free cfg s)))
    ({ s' with listing := some (s.callId, s.now_ms), listed := [] }, [e])

/-- Attempts and claims whose lease would be over give their places back: their jobs are due
again. -/
def expire (s : State) (now_ms : Int64) : State :=
  { s with running := s.running.filter (leased cfg now_ms ·.since_ms)
           claims := s.claims.filter (leased cfg now_ms ·.2) }

def tick (s : State) (now_ms : Int64) (salt : Nat) : State × List (Eff Q A W R) :=
  let s := { expire cfg s now_ms with now_ms, salt := some salt }
  let (s, finishes) := flush cfg (if waiting cfg s.finish now_ms then s else unsent s)
  let (s, listings) := list cfg s
  (s, finishes ++ listings)

def attempt (j : Job W) : Eff Q A W R := .emit (.run j.run j.lease cfg.attempt_ms j.work)

/-- The jobs of a listing the worker claims: as many as it has room for, from the part its
salt and its turn name, or from the start when that part is empty. -/
def chosen (s : State) (ids : List Int64) : List Int64 :=
  let part := ids.drop ((s.salt.getD 0 + s.turn) % cfg.spread.val * free cfg s)
  (if part.isEmpty then ids else part).take (free cfg s)

omit [DecidableEq R] in
theorem chosen_earliest (s : State) (ids : List Int64) (h : (s.salt.getD 0 + s.turn) % cfg.spread.val = 0) :
    chosen cfg s ids = ids.take (free cfg s) := by
  simp [chosen, h]

/-- Claim the next job chosen, while there is room: the claim takes a place. -/
def claimNext (s : State) : State × List (Eff Q A W R) :=
  match s.listed with
  | id :: rest =>
    if free cfg s = 0 then ({ s with listed := [] }, [])
    else
      let (s', e) := call s (.inr (.claim id s.now_ms))
      ({ s' with claims := s.claims ++ [(s.callId, s.now_ms)], listed := rest }, [e])
  | [] => (s, [])

/-- The answer to the listing out: its jobs chosen, the turn counted, and the first claimed. -/
def enlisted (s : State) (r : Db.Reply (A ⊕ Ans W)) : State × List (Eff Q A W R) :=
  if s.listing.map (·.1) = some r.id then
    claimNext cfg (match r.result with
      | .committed (.inr (.due ids)) =>
        { s with listing := none, listed := chosen cfg s ids, turn := s.turn + 1 }
      | _ => { s with listing := none })
  else (s, [])

/-- A committed claim that gives a job starts an attempt at it, leased since the claim was
sent. -/
def started (s : State) (since_ms : Int64) : Db.Result (A ⊕ Ans W) → State × List (Eff Q A W R)
  | .committed (.inr (.claimed (some j))) =>
    ({ s with running := s.running ++ [⟨j.id, j.lease, since_ms⟩] }, [attempt cfg j])
  | _ => (s, [])

/-- The answer to a claim out: the attempt at the job it gives takes the claim's place, and the
next job chosen is claimed. -/
def claimed (s : State) (r : Db.Reply (A ⊕ Ans W)) : State × List (Eff Q A W R) :=
  match s.claims.find? (·.1 == r.id) with
  | some c =>
    let (s, runs) := started cfg { s with claims := s.claims.erase c } c.2 r.result
    let (s, claims) := claimNext cfg s
    (s, runs ++ claims)
  | none => (s, [])

/-- The answer to a call to the store: to a claim out, to the listing out, or to the batch
out. -/
def stored (s : State) (r : Db.Reply (A ⊕ Ans W)) : State × List (Eff Q A W R) :=
  let (s, runs) := claimed cfg s r
  let (s, claims) := enlisted cfg s r
  let (s, finishes) := finished cfg s r
  (s, runs ++ claims ++ finishes)

/-- An attempt's answer, kept to be recorded. An answer to an attempt the worker does not hold
(one from before a restart) is kept too, while there is room: the lease says whether it still
counts. -/
def ran (s : State) (id lease : Int64) (reply : Rpc.Reply R) : State × List (Eff Q A W R) :=
  let verdict := match reply with
    | .answer r => cfg.classify r
    | .unknown => .retry "no answer by the deadline"
  let s := { s with running := s.running.filter fun a => !(a.id = id ∧ a.lease = lease) }
  if free cfg s = 0 then flushReady cfg s
  else flushReady cfg { s with answers := s.answers ++ [⟨id, lease, verdict⟩] }

def step (s : State) : In Q A W R → State × List (Eff Q A W R)
  | .tick now_ms salt => tick cfg s now_ms salt
  | .store r => stored cfg s r
  | .ran id lease reply => ran cfg s id lease reply
  | .submit q => let (s, e) := call s (.inl q); (s, [e])

def actor : (sig Q A W R).Actor () State where
  init := {}
  step := step cfg
  -- A crash keeps the count of calls and the salt, so that a reply to a call before it answers no
  -- call after it.
  recover s := ({ nextCall := s.nextCall, salt := s.salt }, [])

abbrev system : System (sig Q A W R) where
  State _ := State
  actor _ := actor cfg
  accept x := ⟨(), x⟩
  boot := [()]

/-! ## The worker's two outsides -/

/-- How the store sees the worker: its calls, and the inputs that answer them. -/
def storePort : Db.Port (sig Q A W R) (Q ⊕ Req) (A ⊕ Ans W) where
  call
    | .store c => some c
    | _ => none
  reply r := .store r
  replied
    | .store r => some r
    | _ => none

/-- The number of an attempt, as the adapter's model counts calls: one for each job and lease,
whatever the worker's own counters were when it was made. -/
def attemptNumber (id lease : Int64) : Nat := id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat

/-- The job and lease of an attempt's number. -/
def attemptOf (call : Nat) : Int64 × Int64 :=
  (Int64.ofNat (call / 2 ^ 64), Int64.ofNat (call % 2 ^ 64))

theorem attemptOf_attemptNumber (id lease : Int64) :
    attemptOf (attemptNumber id lease) = (id, lease) := by
  have h := lease.toBitVec.isLt
  have hd : (id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat) / 2 ^ 64 = id.toBitVec.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]
  have hm : (id.toBitVec.toNat * 2 ^ 64 + lease.toBitVec.toNat) % 2 ^ 64 = lease.toBitVec.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  simp [attemptOf, attemptNumber, hd, hm]

/-- How the adapter sees the worker: an attempt is a call under its run as its key. A
transaction of the application may carry an event the service reported (a webhook): `event`
says which. -/
def runPort {E : Type} (event : Q → Option E := fun _ => none) :
    Rpc.Port (sig Q A W R) (Idempotent.Keyed Jobs.Run W) R E where
  called
    | .run run lease deadline_ms work => some ⟨attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | _ => none
  replied
    | .ran id lease reply => some (attemptNumber id lease, reply)
    | _ => none
  notified
    | .submit q => event q
    | _ => none

/-- How an adapter that takes no idempotency key, such as an email API's, sees the worker: an
attempt at a job sends the message `render` makes of its work, as call `attemptNumber id lease`,
and its answer comes back as `ran`. -/
def callPort {M : Type} (render : W → M) : Email.Port (sig Q A W R) M R where
  called
    | .run run lease deadline_ms work => some ⟨attemptNumber run.job lease, deadline_ms, render work⟩
    | _ => none
  reply call r := let (id, lease) := attemptOf call; .ran id lease r
  replied
    | .ran id lease reply => some (attemptNumber id lease, reply)
    | _ => none

/-- The inputs the clients of the worker's model send: ticks, and the application's
transactions. -/
def isClient : In Q A W R → Bool
  | .tick .. | .submit _ => true
  | _ => false

/-- The inputs the service does not send: all but answers to attempts and the events it
reports. -/
def isStored {E : Type} (event : Q → Option E) : In Q A W R → Bool
  | .ran .. => false
  | .submit q => (event q).isNone
  | _ => true

/-- The worker's outsides: its clients (any clock, and the application), the store, with the
application's transactions beside the worker's, and the service the attempts go to, which also
sends the transactions that carry an event it reported (`event`). A call to the store takes
effect at one of the contexts `ctxs` gives it. -/
def world {D S E : Type} (clients : Outside (sig Q A W R) D) (dbcfg : Db.Config)
    (h : Handler (Q ⊕ Req) (A ⊕ Ans W)) (start : Db) (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx h.ids) := fun _ => [{}]) :
    Outside (sig Q A W R) ((D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) :=
  (clients.both (Db.outside dbcfg h start storePort ctxs) isClient).both (Rpc.outside (runPort event) svc)
    (isStored event)

end Lanes.Db.Worker
