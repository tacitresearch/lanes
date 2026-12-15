/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Mail
public import Lanes.Web.IO.App

/-!
# In-memory fake mail transport for tests

Records every `(idempotencyKey, Message)` pair sent by the application or outbox worker, with
configurable fault injection (accept, transient retryable 503/429, permanent 400 rejection, or
network failure), so tests can verify email delivery end-to-end with zero network I/O.
-/

public section

namespace Lanes.Testing.Mail

open Std Std.Async Lanes Lanes.Db Lanes.Http Lanes.Mail

/-- Fault mode for the in-memory fake mail transport. -/
inductive Fault where
  /-- Accept the message with HTTP `202 Accepted` (recorded in `delivered`). -/
  | accept
  /-- Transient failure (default `503`, or `429`), triggering `Jobs.Verdict.retry`. -/
  | transient (status : Nat := 503)
  /-- Permanent failure (default `400`), triggering `Jobs.Verdict.fatal`. -/
  | permanent (status : Nat := 400)
  /-- Simulated network timeout / transport error (`Rpc.Reply.unknown`), triggering retry. -/
  | networkFailure
  deriving DecidableEq, Repr

/-- A single recorded email delivery attempt. -/
structure SentEntry where
  idempotencyKey : String
  message : Mail.Message
  deriving DecidableEq, Repr

/-- In-memory fake mail transport recording all attempted and accepted deliveries, with
configurable fault injection. -/
structure Fake where
  private attemptsRef : IO.Ref (List SentEntry)
  private deliveredRef : IO.Ref (List SentEntry)
  private faultQueueRef : IO.Ref (List Fault)
  private defaultFaultRef : IO.Ref Fault

/-- Create a fresh fake mail transport with `default` fault behavior (`.accept` by default). -/
def Fake.new (default : Fault := .accept) : IO Fake := do
  return {
    attemptsRef := ← IO.mkRef []
    deliveredRef := ← IO.mkRef []
    faultQueueRef := ← IO.mkRef []
    defaultFaultRef := ← IO.mkRef default
  }

/-- Set the fallback fault behavior used when the scripted fault queue is empty. -/
def Fake.setFault (f : Fake) (fault : Fault) : IO Unit :=
  f.defaultFaultRef.set fault

/-- Enqueue a sequence of faults to be consumed one per send attempt (FIFO). Once drained,
falls back to the default fault. -/
def Fake.queueFaults (f : Fake) (faults : List Fault) : IO Unit :=
  f.faultQueueRef.modify (· ++ faults)

/-- All `(idempotencyKey, Message)` attempts received by this fake, in send order. -/
def Fake.sent (f : Fake) : IO (List SentEntry) :=
  f.attemptsRef.get

/-- All `(idempotencyKey, Message)` pairs accepted with 2xx by this fake, in send order. -/
def Fake.delivered (f : Fake) : IO (List SentEntry) :=
  f.deliveredRef.get

/-- Clear recorded attempts, deliveries, and queued faults. -/
def Fake.clear (f : Fake) : IO Unit := do
  f.attemptsRef.set []
  f.deliveredRef.set []
  f.faultQueueRef.set []

private def Fake.nextFault (f : Fake) : IO Fault := do
  let queued ← f.faultQueueRef.modifyGet fun
    | [] => (none, [])
    | x :: xs => (some x, xs)
  match queued with
  | some fault => return fault
  | none => f.defaultFaultRef.get

/-- Perform a single in-memory delivery attempt under `idempotencyKey`, returning the
simulated HTTP response or client failure. -/
def Fake.send (f : Fake) (idempotencyKey : String) (msg : Mail.Message) :
    IO (Except Http.Client.Failure Http.Response) := do
  let entry : SentEntry := ⟨idempotencyKey, msg⟩
  f.attemptsRef.modify (· ++ [entry])
  match ← f.nextFault with
  | .accept =>
    f.deliveredRef.modify (· ++ [entry])
    return .ok {
      status := 202
      headers := [("Content-Type", "application/json")]
      body := "{\"ok\":true}".toUTF8
    }
  | .transient status =>
    return .ok {
      status := status
      headers := [("Content-Type", "application/json")]
      body := "{\"error\":\"transient\"}".toUTF8
    }
  | .permanent status =>
    return .ok {
      status := status
      headers := [("Content-Type", "application/json")]
      body := "{\"error\":\"rejected\"}".toUTF8
    }
  | .networkFailure =>
    return .error .timedOut

/-- Worker call adapter plugging `Fake` directly into `Db.Worker.start` or `App.BoundWorker`,
using the job run's idempotency key (`Run.sentKey name`). -/
def Fake.call (f : Fake) (name : Jobs.KeyName) :
    Lease.Call Mail.Message → Nat → Async (Rpc.Reply Http.Response) :=
  fun call _deadline_ms => do
    let key := call.run.sentKey name none
    let res ← f.send key call.work
    return Http.Client.Failure.toReply res

/-- Bind a pure `Mail.worker` to this in-memory fake transport for zero-network tests. -/
def Fake.boundWorker {S E : Type} [DbState S]
    (f : Fake) (w : App.Worker S E) (name : Jobs.KeyName)
    (hW : w.W = Mail.Message := by rfl)
    (hA : w.A = Http.Response := by rfl) : App.BoundWorker S E :=
  { worker := w
    call := fun call deadline_ms =>
      hA ▸ f.call name (hW ▸ call) deadline_ms }

end Lanes.Testing.Mail
