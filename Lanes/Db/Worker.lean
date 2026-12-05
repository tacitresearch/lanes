/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Model
public import Lanes.Outside.Idempotent

/-!
# The worker: jobs out of the table, through an adapter, and their answers back in

The worker is a pure `Lanes.Model.Process`: it decides, and the runtime and adapters only carry out
what it emits. At each `tick` with room for a job it lists the jobs due (`Jobs.Req.due`), then
claims jobs of the listing one at a time, each by its id in a transaction of its own
(`Jobs.Req.claim`), while it has room. Each job a committed claim gives it is an attempt: an output
`run`, which the job's adapter performs with the job's run as the idempotency key (`Job.run`), and
whose answer, or `unknown`, comes back as `ran`. The worker then records it (`Jobs.Req.finish`),
with what `classify` makes of it.

The worker has `batch_max` places (`held`, `Within`), batches answers up to `finish_max`, spreads
listings across `spread` partitions starting from its `salt`, and keeps nothing across crashes that
a restart may not lose (`now_ms`, `nextCall`, `salt`).

To compose the worker with an application's own transactions `Q → A` sharing the same database,
`Worker.withApp` places `Worker.process` in parallel (`Process.par`) with a stateless application
submitter `appProcess Q A`. Theorems: `Lanes/Db/WorkerSound.lean` and `Lanes/Db/JobsContract.lean`.
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs Lanes.Model

/-- A count of at least one. -/
abbrev Positive := { n : Nat // 0 < n }

instance (n : Nat) : OfNat Positive (n + 1) := ⟨⟨n + 1, Nat.succ_pos n⟩⟩

/-- Every limit is explicit. -/
structure Config (R : Type) where
  jobs : Jobs.Config := {}
  /-- How long the adapter waits for an attempt's answer before it says `unknown`; less than
  `jobs.lease_ms`, so that a job is not due again while its attempt may still be answered. -/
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

inductive In (W R : Type) where
  /-- The wall clock's time, and a number the process drew at its start. -/
  | tick (now_ms : Int64) (salt : Nat)
  | store (reply : Db.Reply (Ans W))
  | ran (id lease : Int64) (reply : Rpc.Reply R)
  deriving DecidableEq, Repr, Hashable

inductive Out (W : Type) where
  | store (call : Db.Call Req)
  /-- An attempt of `run` under lease `lease`, to be answered by `deadline_ms`. -/
  | run (run : Jobs.Run) (lease : Int64) (deadline_ms : Nat) (work : W)
  deriving DecidableEq, Repr, Hashable

variable {W R : Type}
variable (cfg : Config R)

/-- The number of the `n`th call of a process that drew `salt`. -/
def callNumber (salt n : Nat) : Nat := salt * 2 ^ 64 + n

def State.callId (s : State) : Nat := callNumber (s.salt.getD 0) s.nextCall

def call (s : State) (r : Req) : State × Out W :=
  ({ s with nextCall := s.nextCall + 1 }, .store ⟨s.callId, r⟩)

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
def flush (s : State) : State × List (Out W) :=
  if s.salt.isNone || s.finish.isSome || s.answers.isEmpty then (s, [])
  else
    let (s', e) := call (W := W) s (.finish s.now_ms (s.answers.take cfg.finish_max.val))
    ({ s' with finish := some (s.callId, s.now_ms), sent := s.answers.take cfg.finish_max.val
               answers := s.answers.drop cfg.finish_max.val }, [e])

/-- Whether the answers that wait are a batch to write now: a full one, or all that can come
before the next tick. -/
def ready (s : State) : Bool :=
  cfg.finish_max.val ≤ s.answers.length || (s.running.isEmpty && s.claims.isEmpty && s.listing.isNone)

def flushReady (s : State) : State × List (Out W) :=
  if ready cfg s then flush cfg s else (s, [])

/-- The batch out is over, and its answers wait again. -/
def unsent (s : State) : State :=
  { s with finish := none, sent := [], answers := s.sent ++ s.answers }

/-- Whether a batch with this result may be recorded by another try. -/
def again : Db.Result (Ans W) → Bool
  | .failed .conflict | .failed .unavailable | .unknown => true
  | .committed _ | .failed (.aborted _) | .failed (.error _) => false

/-- The answer to the batch out. Recorded, or refused for good: the next batch goes. Else its
answers wait for the next tick. -/
def finished (s : State) (r : Db.Reply (Ans W)) : State × List (Out W) :=
  if s.finish.map (·.1) = some r.id then
    if again r.result then (unsent s, []) else flushReady cfg { s with finish := none, sent := [] }
  else flushReady cfg s

/-- List the jobs due, unless a listing or a claim is out and waited for, or there is no room. -/
def list (s : State) : State × List (Out W) :=
  if waiting cfg s.listing s.now_ms || s.claims.any (fun c => waiting cfg (some c) s.now_ms) || free cfg s = 0 then (s, [])
  else
    let (s', e) := call (W := W) s (.due s.now_ms (cfg.spread.val * free cfg s))
    ({ s' with listing := some (s.callId, s.now_ms), listed := [] }, [e])

/-- Attempts and claims whose lease would be over give their places back: their jobs are due
again. -/
def expire (s : State) (now_ms : Int64) : State :=
  { s with running := s.running.filter (leased cfg now_ms ·.since_ms)
           claims := s.claims.filter (leased cfg now_ms ·.2) }

def tick (s : State) (now_ms : Int64) (salt : Nat) : State × List (Out W) :=
  let s := { expire cfg s now_ms with now_ms, salt := some salt }
  let (s, finishes) := flush cfg (if waiting cfg s.finish now_ms then s else unsent s)
  let (s, listings) := list cfg s
  (s, finishes ++ listings)

def attempt (j : Job W) : Out W := .run j.run j.lease cfg.attempt_ms j.work

/-- The jobs of a listing the worker claims: as many as it has room for, from the part its
salt and its turn name, or from the start when that part is empty. -/
def chosen (s : State) (ids : List Int64) : List Int64 :=
  let part := ids.drop ((s.salt.getD 0 + s.turn) % cfg.spread.val * free cfg s)
  (if part.isEmpty then ids else part).take (free cfg s)

theorem chosen_earliest (s : State) (ids : List Int64) (h : (s.salt.getD 0 + s.turn) % cfg.spread.val = 0) :
    chosen cfg s ids = ids.take (free cfg s) := by
  simp [chosen, h]

/-- Claim the next job chosen, while there is room: the claim takes a place. -/
def claimNext (s : State) : State × List (Out W) :=
  match s.listed with
  | id :: rest =>
    if free cfg s = 0 then ({ s with listed := [] }, [])
    else
      let (s', e) := call (W := W) s (.claim id s.now_ms)
      ({ s' with claims := s.claims ++ [(s.callId, s.now_ms)], listed := rest }, [e])
  | [] => (s, [])

/-- The answer to the listing out: its jobs chosen, the turn counted, and the first claimed. -/
def enlisted (s : State) (r : Db.Reply (Ans W)) : State × List (Out W) :=
  if s.listing.map (·.1) = some r.id then
    claimNext cfg (match r.result with
      | .committed (.due ids) =>
        { s with listing := none, listed := chosen cfg s ids, turn := s.turn + 1 }
      | _ => { s with listing := none })
  else (s, [])

/-- A committed claim that gives a job starts an attempt at it, leased since the claim was
sent. -/
def started (s : State) (since_ms : Int64) : Db.Result (Ans W) → State × List (Out W)
  | .committed (.claimed (some j)) =>
    ({ s with running := s.running ++ [⟨j.id, j.lease, since_ms⟩] }, [attempt cfg j])
  | _ => (s, [])

/-- The answer to a claim out: the attempt at the job it gives takes the claim's place, and the
next job chosen is claimed. -/
def claimed (s : State) (r : Db.Reply (Ans W)) : State × List (Out W) :=
  match s.claims.find? (·.1 == r.id) with
  | some c =>
    let (s, runs) := started cfg { s with claims := s.claims.erase c } c.2 r.result
    let (s, claims) := claimNext cfg s
    (s, runs ++ claims)
  | none => (s, [])

/-- The answer to a call to the store: to a claim out, to the listing out, or to the batch
out. -/
def stored (s : State) (r : Db.Reply (Ans W)) : State × List (Out W) :=
  let (s, runs) := claimed cfg s r
  let (s, claims) := enlisted cfg s r
  let (s, finishes) := finished cfg s r
  (s, runs ++ claims ++ finishes)

/-- An attempt's answer, kept to be recorded. An answer to an attempt the worker does not hold
(one from before a restart) is kept too, while there is room: the lease says whether it still
counts. -/
def ran (s : State) (id lease : Int64) (reply : Rpc.Reply R) : State × List (Out W) :=
  let verdict := match reply with
    | .answer r => cfg.classify r
    | .unknown => .retry "no answer by the deadline"
  let s := { s with running := s.running.filter fun a => !(a.id = id ∧ a.lease = lease) }
  if free cfg s = 0 then flushReady cfg s
  else flushReady cfg { s with answers := s.answers ++ [⟨id, lease, verdict⟩] }

def step (s : State) : In W R → State × List (Out W)
  | .tick now_ms salt => tick cfg s now_ms salt
  | .store r => stored cfg s r
  | .ran id lease reply => ran cfg s id lease reply

/-- The worker as a pure crash-only `Lanes.Model.Process`. -/
def process : Process State (In W R) (Out W) where
  init := {}
  step := step cfg
  -- A crash keeps the count of calls, the salt, and the clock, so that a reply to a call before it
  -- answers no call after it and a flush before the next tick never stamps time 0.
  recover s := ({ now_ms := s.now_ms, nextCall := s.nextCall, salt := s.salt }, [])

/-! ## Attempt numbering and standalone ports -/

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

/-- Standalone store port for a worker without application transactions. -/
def standaloneStorePort : Db.Port (In W R) (Out W) Req (Ans W) where
  call
    | .store c => some c
    | .run .. => none
  reply r := .store r
  replied
    | .store r => some r
    | .tick .. | .ran .. => none

/-- Standalone RPC port for a worker's attempts. -/
def standaloneRunPort {E : Type} : Rpc.Port (In W R) (Out W) (Idempotent.Keyed Jobs.Run W) R E where
  called
    | .run run lease deadline_ms work => some ⟨attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | .store _ => none
  replied
    | .ran id lease reply => some (attemptNumber id lease, reply)
    | .tick .. | .store _ => none

/-! ## Composing a worker with an application via `Process.par` -/

/-- A stateless application submitter: turns each application request `q : Q` into a numbered
`Db.Call Q` to the shared database, ignoring store replies. -/
def appProcess (Q A : Type) : Process Nat (Q ⊕ Db.Reply A) (Db.Call Q) where
  init := 0
  step n
    | .inl q => (n + 1, [⟨n, q⟩])
    | .inr _ => (n, [])
  recover n := (n, [])

/-- Combined input of a worker running alongside an application on the same database. -/
abbrev AppIn (Q A W R : Type) := In W R ⊕ (Q ⊕ Db.Reply A)

/-- Combined output of a worker running alongside an application on the same database. -/
abbrev AppOut (Q W : Type) := Out W ⊕ Db.Call Q

/-- Worker composed in parallel with an application submitter via `Process.par`. -/
def withApp (Q A : Type) : Process (State × Nat) (AppIn Q A W R) (AppOut Q W) :=
  (process cfg).par (appProcess Q A)

/-- How the shared store sees `withApp`: worker calls take even ids (`2 * id`) and application
calls take odd ids (`2 * id + 1`). -/
def storePort {Q A : Type} : Db.Port (AppIn Q A W R) (AppOut Q W) (Q ⊕ Req) (A ⊕ Ans W) where
  call
    | .inl (.store c) => some ⟨2 * c.id, .inr c.request⟩
    | .inl (.run ..) => none
    | .inr c => some ⟨2 * c.id + 1, .inl c.request⟩
  reply r :=
    match r.result with
    | .committed (.inl a) => .inr (.inr ⟨r.id / 2, .committed a⟩)
    | .committed (.inr a) => .inl (.store ⟨r.id / 2, .committed a⟩)
    | .failed why =>
      if r.id % 2 == 0 then .inl (.store ⟨r.id / 2, .failed why⟩)
      else .inr (.inr ⟨r.id / 2, .failed why⟩)
    | .unknown =>
      if r.id % 2 == 0 then .inl (.store ⟨r.id / 2, .unknown⟩)
      else .inr (.inr ⟨r.id / 2, .unknown⟩)
  replied
    | .inl (.store r) => some ⟨2 * r.id, r.result.map .inr⟩
    | .inr (.inr r) => some ⟨2 * r.id + 1, r.result.map .inl⟩
    | .inl (.tick ..) | .inl (.ran ..) | .inr (.inl _) => none

/-- How the external adapter sees `withApp`: worker attempts are calls under their run key, and
application requests may carry unsolicited service events (`event`). -/
def runPort {Q A E : Type} (event : Q → Option E := fun _ => none) :
    Rpc.Port (AppIn Q A W R) (AppOut Q W) (Idempotent.Keyed Jobs.Run W) R E where
  called
    | .inl (.run run lease deadline_ms work) =>
      some ⟨attemptNumber run.job lease, deadline_ms, ⟨some run, work⟩⟩
    | .inl (.store _) | .inr _ => none
  replied
    | .inl (.ran id lease reply) => some (attemptNumber id lease, reply)
    | .inl (.tick ..) | .inl (.store _) | .inr _ => none
  notified
    | .inr (.inl q) => event q
    | .inl _ | .inr (.inr _) => none

/-- Inputs sent by clients (clock ticks and application transactions). -/
def isClient {Q A : Type} : AppIn Q A W R → Bool
  | .inl (.tick ..) | .inr (.inl _) => true
  | .inl (.store _) | .inl (.ran ..) | .inr (.inr _) => false

/-- Inputs not sent by the external service (all except attempt replies and webhook events). -/
def isStored {Q A E : Type} (event : Q → Option E) : AppIn Q A W R → Bool
  | .inl (.ran ..) => false
  | .inr (.inl q) => (event q).isNone
  | .inl (.tick ..) | .inl (.store _) | .inr (.inr _) => true

/-- The composed outside of `withApp`: clients (clock + application), the shared database store
with the application's transactions beside the worker's, and the external service. -/
def world {Q A D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    (clients : Outside (AppIn Q A W R) (AppOut Q W) D) (dbcfg : Db.Config)
    (h : Handler (Q ⊕ Req) (A ⊕ Ans W)) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E)
    (event : Q → Option E := fun _ => none)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx h.ids) := fun _ => [{}]) :
    Outside (AppIn Q A W R) (AppOut Q W) ((D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) :=
  (clients.combine (Db.outside dbcfg h start storePort ctxs) isClient).combine
    (Rpc.outside (runPort event) svc) (isStored event)

end Lanes.Db.Worker
