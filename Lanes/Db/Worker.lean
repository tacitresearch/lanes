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
attempt: an output `run`, which the job's adapter performs (the HTTP client, SES, S3, a payment
service) with the job's id as the idempotency key, and whose answer, or `unknown`, comes back
as `ran`. The worker then records it (`Jobs.Req.finish`), with what `classify` makes of it.

Workers on one table list the same jobs. A listing asks for `spread` times the jobs the worker
has room for, and the worker claims one part of it (`chosen`): the part moves with each listing
and starts at the worker's `salt`, a number its process drew, so two workers seldom claim the
same jobs. Of every `spread` listings in a row, one claims the earliest jobs
(`chosen_earliest`).

It keeps nothing that a restart may not lose. A claim whose answer is lost, an attempt whose
answer never comes, a `finish` that fails: the lease of the job runs out, and the next claim
takes it again, for another attempt under the same key. That is why a job is performed at
least once, and why the key is what makes it take effect at most once.

An attempt is named by its job and lease (`runPort`, and `callPort` for an adapter that takes
no idempotency key): never by a counter the worker keeps, which starts again at a restart, so
that an answer to an attempt before a restart is never taken for one after it.

`submit` stands, in the model, for the transactions of the application, which run on the same
database at any moment; in production nothing sends it. Theorems: `Lanes/Db/WorkerSound.lean`.
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs

/-- Every limit is explicit (rule 2.6). -/
structure Config (R : Type) where
  jobs : Jobs.Config := {}
  /-- How long the adapter waits for an attempt's answer before it says `unknown`; less than
  `jobs.lease_ms`, so that a job is not due again while its attempt may still be answered. It
  bounds the adapter's own timeout and does not replace it: an attempt waits for the shorter of
  the two, so that a shorter timeout the application gave its client holds. -/
  attempt_ms : Nat := 30000
  /-- A listing or a claim not answered in this long is given up on, and the next tick lists
  again. -/
  claim_ms : Nat := 30000
  /-- A listing asks for this many times the jobs the worker has room for, at least one. -/
  spread : Nat := 4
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
  /-- The latest salt a tick gave. -/
  salt : Nat := 0
  /-- The listing or the claim out, if any: its call and when it was sent. -/
  claim : Option (Nat × Int64) := none
  /-- The jobs chosen from the last listing and not yet claimed. -/
  listed : List Int64 := []
  running : List Attempt := []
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
  /-- An attempt at job `id` under lease `lease`, to be answered by `deadline_ms`. -/
  | run (id lease : Int64) (deadline_ms : Nat) (work : W)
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

def call (s : State) (r : Q ⊕ Req) : State × Eff Q A W R :=
  ({ s with nextCall := s.nextCall + 1 }, .emit (.store ⟨s.nextCall, r⟩))

/-- Attempts claimed longer ago than a lease are over: their jobs are due again. -/
def expire (s : State) (now_ms : Int64) : List Attempt :=
  s.running.filter fun a => now_ms < a.since_ms + Int64.ofNat cfg.jobs.lease_ms

def free (s : State) : Nat := cfg.jobs.batch_max - s.running.length

/-- Whether a listing or a claim is out, sent less than `claim_ms` ago. -/
def waiting (s : State) (now_ms : Int64) : Bool :=
  match s.claim with
  | some (_, sent) => now_ms < sent + Int64.ofNat cfg.claim_ms
  | none => false

def tick (s : State) (now_ms : Int64) (salt : Nat) : State × List (Eff Q A W R) :=
  let s := { s with now_ms, salt, running := expire cfg s now_ms }
  if waiting cfg s now_ms || free cfg s = 0 then (s, [])
  else
    let (s', e) := call s (.inr (.due now_ms (cfg.spread * free cfg s)))
    ({ s' with claim := some (s.nextCall, now_ms), listed := [] }, [e])

def attempt (j : Job W) : Eff Q A W R := .emit (.run j.id j.lease cfg.attempt_ms j.work)

/-- The jobs of a listing the worker claims: as many as it has room for, from the part its
salt and its turn name, or from the start when that part is empty. -/
def chosen (s : State) (ids : List Int64) : List Int64 :=
  let part := ids.drop ((s.salt + s.turn) % cfg.spread * free cfg s)
  (if part.isEmpty then ids else part).take (free cfg s)

omit [DecidableEq R] in
theorem chosen_earliest (s : State) (ids : List Int64) (h : (s.salt + s.turn) % cfg.spread = 0) :
    chosen cfg s ids = ids.take (free cfg s) := by
  simp [chosen, h]

/-- A committed claim that gives a job starts an attempt at it, if there is room. -/
def started (s : State) : Db.Result (A ⊕ Ans W) → State × List (Eff Q A W R)
  | .committed (.inr (.claimed (some j))) =>
    if free cfg s = 0 then (s, [])
    else ({ s with running := s.running ++ [⟨j.id, j.lease, s.now_ms⟩] }, [attempt cfg j])
  | _ => (s, [])

/-- A listing answered: its jobs chosen, and the turn counted. -/
def listing (s : State) : Db.Result (A ⊕ Ans W) → State
  | .committed (.inr (.due ids)) => { s with listed := chosen cfg s ids, turn := s.turn + 1 }
  | _ => s

/-- Claim the next job chosen, while there is room. -/
def claimNext (s : State) : State × List (Eff Q A W R) :=
  match s.listed with
  | id :: rest =>
    if free cfg s = 0 then ({ s with claim := none, listed := [] }, [])
    else
      let (s', e) := call s (.inr (.claim id s.now_ms))
      ({ s' with claim := some (s.nextCall, s.now_ms), listed := rest }, [e])
  | [] => ({ s with claim := none }, [])

/-- The answer to a call to the store. A committed claim starts an attempt. The answer to the
listing or the claim that is out goes on to the next job chosen. -/
def stored (s : State) (r : Db.Reply (A ⊕ Ans W)) : State × List (Eff Q A W R) :=
  let (s, runs) := started cfg s r.result
  if s.claim.map (·.1) = some r.id then
    let (s, claims) := claimNext cfg (listing cfg s r.result)
    (s, runs ++ claims)
  else (s, runs)

/-- An attempt's answer, recorded. An answer to an attempt the worker does not hold (one from
before a restart) is recorded too: the lease says whether it still counts. -/
def ran (s : State) (id lease : Int64) (reply : Rpc.Reply R) : State × List (Eff Q A W R) :=
  let verdict := match reply with
    | .answer r => cfg.classify r
    | .unknown => .retry "no answer by the deadline"
  let s := { s with running := s.running.filter fun a => !(a.id = id ∧ a.lease = lease) }
  let (s, e) := call s (.inr (.finish id lease s.now_ms verdict))
  (s, [e])

def step (s : State) : In Q A W R → State × List (Eff Q A W R)
  | .tick now_ms salt => tick cfg s now_ms salt
  | .store r => stored cfg s r
  | .ran id lease reply => ran cfg s id lease reply
  | .submit q => let (s, e) := call s (.inl q); (s, [e])

def actor : (sig Q A W R).Actor () State where
  init := {}
  step := step cfg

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

/-- How the adapter sees the worker: an attempt is a call under the job's id as its key. A
transaction of the application may carry an event the service reported (a webhook): `event`
says which. -/
def runPort {E : Type} (event : Q → Option E := fun _ => none) :
    Rpc.Port (sig Q A W R) (Idempotent.Keyed Int64 W) R E where
  called
    | .run id lease deadline_ms work => some ⟨attemptNumber id lease, deadline_ms, ⟨some id, work⟩⟩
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
    | .run id lease deadline_ms work => some ⟨attemptNumber id lease, deadline_ms, render work⟩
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
    (h : Handler (Q ⊕ Req) (A ⊕ Ans W)) (start : Db) (svc : Rpc.Server S (Idempotent.Keyed Int64 W) R E)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx h.ids) := fun _ => [{}]) :
    Outside (sig Q A W R) ((D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) :=
  (clients.both (Db.outside dbcfg h start storePort ctxs) isClient).both (Rpc.outside (runPort event) svc)
    (isStored event)

end Lanes.Db.Worker
