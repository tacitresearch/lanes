/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A prototype of two checks that an actor decides on nothing it kept of what the store answered
(rule 3.10), for any system with a store port.

- **Another instance.** `Stale.driver` is a scenario for the checker. Its clients send the
  system's requests in any order, the store's model answers its calls, and before any of those
  moments a transaction of another instance of the application may commit and be answered
  (`Stale.elsewhere`). A monitor judges every output that is not a call against a spec in which
  each request is one transaction (`Stale.atomic`). The author gives the requests and the spec,
  and writes no interleaving.
- **A reply is forgotten.** `Stale.Forgets` says that after a reply of the store an actor's
  state, the messages it sends, its timers and its calls to the store are the same whatever the
  reply answered. Only what it tells its clients may differ. It is a property of `step` alone,
  with no spec and no run.

The fixture is a relay over a counter, in three kinds. `relay` keeps nothing. `caching` keeps
the count the store last answered and answers a read with it. `twoStep` reads the count in one
transaction and writes one more in a second. The scenario finds the stale read and the lost
write, and `Forgets` holds of `relay` alone.
-/

namespace Tests.Stale

open Lanes Lanes.Db

/-! ## Another instance, for any system with a store port -/

section Scenario

variable {σ : Signature} {Q A S : Type} [DecidableEq Q] [DecidableEq A] [BEq S]

/-- What the scenario keeps: the requests still to send, the other instance's transactions still
to run, the store's model, and the monitor. The monitor is told a transaction of the other
instance as an input, and its answer as an output. -/
abbrev Seen (σ : Signature) (Q A S : Type) [DecidableEq Q] [DecidableEq A] [BEq S] :=
  List σ.In × List Q × Db.State Q A × Check.Monitor (σ.In ⊕ Q) (σ.Out ⊕ Q) S

/-- The spec of a system that answers each request with one transaction: `ask` gives the
transaction an input stands for, which answers the output owed. A transaction of another instance
changes the database and tells this system's clients nothing. -/
def atomic (h : Handler Q A) (start : Db) (ask : σ.In → Option (Txn σ.Out)) :
    Service (σ.In ⊕ Q) (σ.Out ⊕ Q) Db where
  init := start
  step db
    | .inl x =>
      match ask x with
      | some t =>
        match t.run db with
        | .ok (out, db') => (db', [.inl out])
        | .error _ => (db, [])
      | none => (db, [])
    | .inr q => ((h.call {} q db).2, [.inr q])

variable (cfg : Db.Config) (port : Port σ Q A) (h : Handler Q A) (start : Db)
  (spec : Service (σ.In ⊕ Q) (σ.Out ⊕ Q) S)

/-- A transaction `q` of another instance, sent and answered committed at this moment as the
call `id`: one successor for each answer the store's model allows. -/
def elsewhere (id : Nat) (d : Seen σ Q A S) (q : Q) : List (Seen σ Q A S) :=
  let (toSend, others, store, monitor) := d
  let sent := store.observe cfg ⟨id, q⟩
  let answers := List.eraseDups <| sent.worlds.flatMap fun w =>
    (w.expand h (fun _ => [{}]) w.fuel).flatMap fun w => (w.done.filter (·.1 == id)).map (·.2)
  answers.filterMap fun a => (sent.allow h (fun _ => [{}]) ⟨id, .committed a⟩).map fun store =>
    (toSend, others.erase q, store, (monitor.input spec (.inr q)).output (.inr q))

/-- A request arrives, or the store answers a call of the system. -/
def arrivals (d : Seen σ Q A S) : List (σ.In × Seen σ Q A S) :=
  let (toSend, others, store, monitor) := d
  ((Driver.anyOrder toSend).inputs toSend).map (fun (x, rest) =>
      (x, rest, others, store, monitor.input spec (.inl x)))
    ++ (Db.samples h port false false store).filterMap fun x =>
      ((Db.outside cfg h start port).allow store x).map fun store => (x, toSend, others, store, monitor)

/-- The clients, the store and another instance. `id` numbers the other instance's calls, and
is a number the system gives no call of its own. -/
def driver (id : Nat) (requests : List σ.In) (others : List Q) : Driver σ (Seen σ Q A S) where
  init := (requests, others, (Db.outside cfg h start port).init, .start spec)
  inputs d := arrivals cfg port h start spec d
    ++ d.2.1.eraseDups.flatMap fun q =>
      (elsewhere cfg h spec id d q).flatMap (arrivals cfg port h start spec)
  observe d out :=
    match port.call out with
    | some c => (d.1, d.2.1, d.2.2.1.observe cfg c, d.2.2.2)
    | none => (d.1, d.2.1, d.2.2.1, d.2.2.2.output (.inl out))

/-- Every output that is not a call is one the spec allows. -/
def refines {sys : System σ} (name : String) : Check.Property (World sys (Seen σ Q A S)) :=
  .always name fun w => w.driver.2.2.2.ok

/-- What `Forgets` compares: every effect but an output to the clients. -/
def quiet {i : σ.Id} : Effect σ i → Bool
  | .emit out => (port.call out).isSome
  | _ => true

/-- No actor keeps, sends on or sends back to the store anything of what the store answered:
after a reply, the state and every effect but the outputs to the clients are the same whatever
the reply's result. -/
def Forgets (sys : System σ) : Prop :=
  ∀ (id : Nat) (r r' : Result A), ∃ (i : σ.Id) (m m' : σ.Msg i),
    sys.accept (port.reply ⟨id, r⟩) = ⟨i, m⟩ ∧ sys.accept (port.reply ⟨id, r'⟩) = ⟨i, m'⟩ ∧
    ∀ ctx s, ((sys.actor i).stepAt ctx s m).1 = ((sys.actor i).stepAt ctx s m').1
      ∧ ((sys.actor i).stepAt ctx s m).2.filter (quiet port)
        = ((sys.actor i).stepAt ctx s m').2.filter (quiet port)

end Scenario

/-! ## The fixture: a relay over a counter -/

def counter : Table :=
  { name := "counter", key := 1, columns := [{ name := "k", ty := .int }, { name := "n", ty := .int }] }

inductive Ask where
  | add
  | read
  | set (n : Int64)
  deriving DecidableEq, Repr, Hashable

def count : Txn Int64 := do
  match ← Txn.get counter [.int 0] with
  | some [_, .int n] => pure n
  | _ => pure 0

/-- `add` and `set` answer the count they left, `read` the count. -/
def handler : Handler Ask Int64 where
  txn
    | .add => do
      let n ← count
      discard <| Txn.upsert counter [.int 0, .int (n + 1)]
      pure (n + 1)
    | .read => count
    | .set n => do
      discard <| Txn.upsert counter [.int 0, .int n]
      pure n

inductive In where
  | request (id : Nat) (q : Ask)
  | store (reply : Reply Int64)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | call (c : Call Ask)
  | answered (id : Nat) (n : Int64)
  | failed (id : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev sig : Signature where
  Id := Unit
  Msg _ := In
  In := In
  Out := Out

inductive Kind where
  | relay
  /-- Keeps the count the store last answered, and answers a read with it. -/
  | caching
  /-- An `add` is a read, then a `set` of one more in a second transaction. -/
  | twoStep
  deriving DecidableEq

/-- The request `id` is the call `2 * id`; the read of a two-step `add` is the call
`2 * id + 1`. -/
def front (kind : Kind) : sig.Actor () (Option Int64) where
  init := none
  step kept
    | .request id .read =>
      match kept with
      | some n => (kept, [.emit (.answered id n)])
      | none => (kept, [.emit (.call ⟨2 * id, .read⟩)])
    | .request id q =>
      if kind = .twoStep ∧ q = .add then (kept, [.emit (.call ⟨2 * id + 1, .read⟩)])
      else (kept, [.emit (.call ⟨2 * id, q⟩)])
    | .store ⟨call, .committed n⟩ =>
      if kind = .twoStep ∧ call % 2 = 1 then (kept, [.emit (.call ⟨call - 1, .set (n + 1)⟩)])
      else (if kind = .caching then some n else kept, [.emit (.answered (call / 2) n)])
    | .store ⟨call, _⟩ => (kept, [.emit (.failed (call / 2))])

abbrev system (kind : Kind) : System sig where
  State _ := Option Int64
  actor _ := front kind
  accept x := ⟨(), x⟩

def port : Port sig Ask Int64 where
  call
    | .call c => some c
    | _ => none
  reply r := .store r
  replied
    | .store r => some r
    | _ => none

instance : sig.Inspect := {}
instance (kind : Kind) : (system kind).Inspect := {}

/-- Each request is one transaction of the handler. -/
def spec : Service (In ⊕ Ask) (Out ⊕ Ask) Db :=
  atomic (σ := sig) handler (Db.empty [counter]) fun
    | .request id q => some ((Out.answered id ·) <$> handler.txn q)
    | .store _ => none

/-- The check of `kind` on `requests`, with the transactions `others` of another instance.
`reached` are the counts request 2 must be seen answered with (rule 5.3). -/
def report (kind : Kind) (requests : List In) (others : List Ask) (reached : List Int64) :=
  Check.system (system kind)
    { driver := driver {} port handler (Db.empty [counter]) spec 0 requests others }
    (refines "every answer is one transaction's" :: reached.map fun n =>
      .sometimes s!"request 2 is answered {n}" fun w => w.state.outbox.contains (.answered 2 n))
    {}

def reads : List In := [.request 1 .read, .request 2 .read]

def adds : List In := [.request 1 .add, .request 2 .read]

/-- The output a violation's trace ends with. -/
def violation {W : Type} (r : Check.Report W (Event sig)) : Option Out :=
  match r.failure with
  | some (.violated "every answer is one transaction's" t) =>
    match t.labels.getLast? with
    | some (.output out) => some out
    | _ => none
  | _ => none

def tests : List (String × Bool) :=
  [ ("stale: a relay answers each read as one transaction, before and after another instance's add",
      (report .relay reads [.add] [0, 1]).ok),
    ("stale: a relay that keeps what it read passes with no other instance",
      (report .caching reads [] [0]).ok),
    ("stale: with another instance adding, its second read is answered the count it kept",
      violation (report .caching reads [.add] []) == some (.answered 2 0)),
    ("stale: an add in two transactions passes with no other instance",
      (report .twoStep adds [] [0, 1]).ok),
    ("stale: with another instance adding between the two, a later read is answered a count that lost an add",
      violation (report .twoStep adds [.add] []) == some (.answered 2 1)) ]

/-! ## A reply is forgotten -/

theorem relay_forgets : Forgets port (system .relay) := by
  intro id r r'
  refine ⟨(), _, _, rfl, rfl, fun ctx s => ?_⟩
  cases r <;> cases r' <;> simp [front, quiet, port]

/-- The caching relay keeps a reply's count. -/
theorem caching_keeps : ¬ Forgets port (system .caching) := by
  intro h
  obtain ⟨_, m, m', hm, hm', hstep⟩ := h 0 (.committed 0) (.committed 1)
  cases hm
  cases hm'
  have := (hstep {} none).1
  simp [front, port] at this

/-- The two-step relay sends a reply's count back to the store. -/
theorem twoStep_keeps : ¬ Forgets port (system .twoStep) := by
  intro h
  obtain ⟨_, m, m', hm, hm', hstep⟩ := h 1 (.committed 0) (.committed 1)
  cases hm
  cases hm'
  have := (hstep {} none).2
  simp [front, port, List.filter, quiet] at this

end Tests.Stale
