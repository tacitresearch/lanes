/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Basic
public import Lanes.Lib.Crypto.Md5

/-!
A multipart upload, for an object too large for one request or one that should survive a part
lost: S3 takes up to 10,000 parts of 5 MiB to 5 GiB each, the last of any size, and makes the
object of the parts a CompleteMultipartUpload lists, in order.

`Plan` cuts a body into parts S3 takes: every part but the last of the part size, at least
5 MiB, no more than 10,000, and together the whole body in order (`Plan.count_le`,
`Plan.range_full`, `Plan.range_next`, `Plan.range_last`). `Flow` is an upload from the server, a
pure machine: what to send next (`Flow.next`) and what an answer, or none, does (`Flow.answer`).
It retries each call up to `maxAttempts` and aborts an upload it gives up on, a Complete not
answered included. When S3 says the upload is gone after a Complete was sent, it asks the
object's `HEAD` and takes the upload for done only on the ETag a Complete of its parts gives
(`Flow.done_completed`). It ends `failed` only when no Complete of the upload can make the
object (`Flow.failed_settled`), and `unknown` when a Complete was sent and neither the abort
nor the `HEAD` was answered. `S3.upload` (`Lanes/Services/S3/IO/Client.lean`) only performs it. It is model-checked
against `Lanes.Multipart`'s model of the store (`Tests/Multipart.lean`).
-/

@[expose] public section

namespace Lanes.S3.Multipart

def minPart_bytes : Nat := 5 * 1024 ^ 2

def maxPart_bytes : Nat := 5 * 1024 ^ 3

def maxParts : Nat := 10000

/-- The largest object S3 holds: 5 TiB. -/
def maxObject_bytes : Nat := 5 * 1024 ^ 4

abbrev PartSize := {n : Nat // minPart_bytes ≤ n ∧ n ≤ maxPart_bytes}

/-- A body of `size` bytes, cut in parts of `partSize` bytes, the last what is left. -/
structure Plan where
  size : Nat
  partSize : PartSize
  fits : size ≤ maxParts * partSize.val
  deriving DecidableEq, Repr, Hashable

namespace Plan

/-- How many parts: one for an empty body. -/
def count (p : Plan) : Nat := max 1 ((p.size + p.partSize.val - 1) / p.partSize.val)

/-- The bytes of part `i`, from 0: from the first, to before the second. -/
def range (p : Plan) (i : Nat) : Nat × Nat :=
  (i * p.partSize.val, min p.size ((i + 1) * p.partSize.val))

def of? (size : Nat) (partSize : PartSize) : Option Plan :=
  if h : size ≤ maxParts * partSize.val then some ⟨size, partSize, h⟩ else none

/-- The smallest part size, in whole MiB and at least 5 MiB, that cuts `size` bytes into at most
10,000 parts. -/
def auto (size : Nat) (h : size ≤ maxObject_bytes) : Plan :=
  { size, partSize := ⟨max minPart_bytes (((size + 9999) / 10000 + 1048575) / 1048576 * 1048576), by
      simp only [maxObject_bytes, minPart_bytes, maxPart_bytes] at *; omega⟩
    fits := by simp only [maxParts, minPart_bytes] at *; omega }

private theorem ceil_spec (size ps : Nat) (hps : 0 < ps) :
    size ≤ (size + ps - 1) / ps * ps ∧ (size + ps - 1) / ps * ps < size + ps := by
  have h := Nat.div_add_mod (size + ps - 1) ps
  have hr := Nat.mod_lt (size + ps - 1) hps
  rw [Nat.mul_comm] at h
  omega

theorem partSize_pos (p : Plan) : 0 < p.partSize.val :=
  Nat.lt_of_lt_of_le (by decide) p.partSize.property.1

/-- At most 10,000 parts, as S3 takes. -/
theorem count_le (p : Plan) : p.count ≤ maxParts := by
  have hps := partSize_pos p
  have ⟨_, hlt⟩ := ceil_spec p.size p.partSize.val hps
  have hfits := p.fits
  have : (p.size + p.partSize.val - 1) / p.partSize.val < maxParts + 1 := by
    refine Nat.lt_of_mul_lt_mul_right (a := p.partSize.val) ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega
  simp only [count, maxParts] at *
  omega

/-- Every part but the last is of the part size, so at least 5 MiB, as S3 requires. -/
theorem range_full (p : Plan) {i : Nat} (h : i + 1 < p.count) :
    (p.range i).2 - (p.range i).1 = p.partSize.val ∧ minPart_bytes ≤ p.partSize.val := by
  have hps := partSize_pos p
  have ⟨_, hlt⟩ := ceil_spec p.size p.partSize.val hps
  have hc : i + 2 ≤ (p.size + p.partSize.val - 1) / p.partSize.val := by
    simp only [count] at h; omega
  have hle := Nat.mul_le_mul_right p.partSize.val hc
  rw [Nat.add_mul] at hle
  refine ⟨?_, p.partSize.property.1⟩
  simp only [range, Nat.add_mul, Nat.one_mul]
  omega

/-- Each part begins where the one before ended. -/
theorem range_next (p : Plan) (i : Nat) (h : i + 1 < p.count) :
    (p.range i).2 = (p.range (i + 1)).1 := by
  have hps := partSize_pos p
  have ⟨_, hlt⟩ := ceil_spec p.size p.partSize.val hps
  have hc : i + 2 ≤ (p.size + p.partSize.val - 1) / p.partSize.val := by
    simp only [count] at h; omega
  have hle := Nat.mul_le_mul_right p.partSize.val hc
  rw [Nat.add_mul] at hle
  simp only [range, Nat.add_mul, Nat.one_mul]
  omega

/-- The first part begins the body and the last ends it. -/
theorem range_last (p : Plan) : (p.range 0).1 = 0 ∧ (p.range (p.count - 1)).2 = p.size := by
  have hps := partSize_pos p
  have ⟨hge, _⟩ := ceil_spec p.size p.partSize.val hps
  refine ⟨by simp [range], ?_⟩
  simp only [range]
  apply Nat.min_eq_left
  have hc : (p.size + p.partSize.val - 1) / p.partSize.val ≤ p.count - 1 + 1 := by
    simp only [count]; omega
  exact Nat.le_trans hge (Nat.mul_le_mul_right _ hc)

end Plan

-- S3's ETag of a multipart object is the MD5 of its parts' MD5s, then `-` and their number.
def etagOf (m : Manifest) : Option String := do
  let digests ← m.val.mapM fun (_, etag) => Bytes.unhex? (etag.replace "\"" "")
  return "\"" ++ Bytes.hex (Md5.hash (digests.foldl (· ++ ·) .empty)) ++ "-"
    ++ toString m.val.length ++ "\""

/-- What the flow sends next. -/
inductive Step where
  | create
  /-- Part `number`, the bytes from `first` to before `stop`. -/
  | part (uploadId : String) (number : PartNumber) (first stop : Nat)
  | complete (uploadId : String) (manifest : Manifest)
  | abort (uploadId : String)
  /-- After a Complete, the upload gone: is its object there? -/
  | check
  deriving DecidableEq, Repr, Hashable

inductive Phase where
  | creating
  /-- The parts answered so far, from the first, with their ETags. -/
  | uploading (uploadId : String) (done : List (PartNumber × String))
  | completing (uploadId : String) (manifest : Manifest)
  /-- The upload is gone after a Complete of `manifest` was sent. -/
  | checking (manifest : Manifest)
  /-- `sent`: the manifest of a Complete sent, which may have taken effect. -/
  | aborting (uploadId : String) (why : String) (sent : Option Manifest)
  | done (etag : Option String)
  /-- No Complete of the upload can make the object from now on. -/
  | failed (why : String)
  /-- A Complete was sent, and neither the abort nor the check after it was answered. -/
  | unknown (why : String)
  deriving DecidableEq, Repr, Hashable

structure Flow where
  key : Key
  plan : Plan
  contentType : Option String := none
  /-- How many times a call is made before the flow gives up on it. -/
  maxAttempts : Nat := 3
  phase : Phase := .creating
  /-- Of the call now due, how many were made. -/
  attempts : Nat := 0
  deriving DecidableEq, Repr, Hashable

namespace Flow

def next (f : Flow) : Option Step :=
  match f.phase with
  | .creating => some .create
  | .uploading id done =>
    (PartNumber.of? (done.length + 1)).map fun n =>
      let (first, stop) := f.plan.range done.length
      .part id n first stop
  | .completing id m => some (.complete id m)
  | .checking _ => some .check
  | .aborting id _ _ => some (.abort id)
  | .done _ | .failed _ | .unknown _ => none

def op (f : Flow) (body : ByteArray) : Step → Op
  | .create => .createUpload f.key f.contentType
  | .part id n first stop => .uploadPart f.key id n (body.extract first stop)
  | .complete id m => .completeUpload f.key id m
  | .abort id => .abortUpload f.key id
  | .check => .head f.key

/-- The call now due failed: made again, or given up on, to `otherwise`. -/
def retry (f : Flow) (otherwise : Phase) : Flow :=
  if f.attempts + 1 < f.maxAttempts then { f with attempts := f.attempts + 1 }
  else { f with phase := otherwise, attempts := 0 }

def moveTo (f : Flow) (phase : Phase) : Flow := { f with phase, attempts := 0 }

/-- An error S3 may give for a call that may succeed if made again. -/
def transient : Answer → Bool
  | .refused status code => status == 200 || 500 ≤ status || code == "SlowDown"
    || code == "RequestTimeout"
  | .unreadable => true
  | .stored _ | .object .. | .found _ | .deleted | .listed _ | .started _ | .completed _
  | .parts _ | .missing => false

def uploaded (f : Flow) (id : String) (done : List (PartNumber × String)) : Flow :=
  if done.length < f.plan.count then f.moveTo (.uploading id done)
  else match Manifest.of? done with
    | some m => f.moveTo (.completing id m)
    | none => f.moveTo (.aborting id "the parts are out of order" none)

def onCreate (f : Flow) : Option Answer → Flow
  | some (.started id) => f.moveTo (.uploading id [])
  | some (.stored _) | some (.object ..) | some (.found _) | some .deleted | some (.listed _)
  | some (.completed _) | some (.parts _) | some .missing | some (.refused ..) | some .unreadable
  | none => f.retry (.failed "the upload could not begin")

def onPart (f : Flow) (id : String) (done : List (PartNumber × String)) : Option Answer → Flow
  | some (.stored (some etag)) =>
    match PartNumber.of? (done.length + 1) with
    | some n => f.uploaded id (done ++ [(n, etag)])
    | none => f.moveTo (.aborting id "too many parts" none)
  | some (.stored none) | some (.object ..) | some (.found _) | some .deleted | some (.listed _)
  | some (.started _) | some (.completed _) | some (.parts _) | some .missing | some (.refused ..)
  | some .unreadable | none => f.retry (.aborting id "a part could not be uploaded" none)

def onComplete (f : Flow) (id : String) (m : Manifest) : Option Answer → Flow
  | some (.completed etag) => f.moveTo (.done etag)
  | some (.refused _ "NoSuchUpload") => f.moveTo (.checking m)
  | some (.refused status code) =>
    if transient (.refused status code) then f.retry (.aborting id "Complete was not answered" m)
    else f.moveTo (.aborting id "Complete was refused" m)
  | some .unreadable | none => f.retry (.aborting id "Complete was not answered" m)
  | some (.stored _) | some (.object ..) | some (.found _) | some .deleted | some (.listed _)
  | some (.started _) | some (.parts _) | some .missing =>
    f.moveTo (.aborting id "Complete was refused" m)

def onCheck (f : Flow) (m : Manifest) : Option Answer → Flow
  | some (.found info) =>
    f.moveTo (if info.etag.isSome && info.etag == etagOf m then .done info.etag
      else .failed "the object there has another ETag")
  | some .missing => f.moveTo (.failed "the upload did not complete")
  | some (.stored _) | some (.object ..) | some .deleted | some (.listed _) | some (.started _)
  | some (.completed _) | some (.parts _) | some (.refused ..) | some .unreadable | none =>
    f.retry (.unknown "the object could not be checked")

def onAbort (f : Flow) (why : String) (sent : Option Manifest) : Option Answer → Flow
  | some .deleted => f.moveTo (.failed why)
  | some (.refused _ "NoSuchUpload") =>
    match sent with
    | some m => f.moveTo (.checking m)
    | none => f.moveTo (.failed why)
  | some (.stored _) | some (.object ..) | some (.found _) | some (.listed _) | some (.started _)
  | some (.completed _) | some (.parts _) | some .missing | some (.refused ..) | some .unreadable
  | none =>
    match sent with
    | some _ => f.retry (.unknown (why ++ "; the abort was not confirmed"))
    | none => f.retry (.failed (why ++ "; the abort was not confirmed"))

/-- What the flow does with the answer to the call `next` gave, or with none by its deadline. -/
def answer (f : Flow) (a : Option Answer) : Flow :=
  match f.phase with
  | .creating => f.onCreate a
  | .uploading id done => f.onPart id done a
  | .completing id m => f.onComplete id m a
  | .checking m => f.onCheck m a
  | .aborting _ why sent => f.onAbort why sent a
  | .done _ | .failed _ | .unknown _ => f

/-- An upload of `size` bytes to `key`, cut as `Plan.auto` cuts it. -/
def start (key : Key) (plan : Plan) (contentType : Option String := none)
    (maxAttempts : Nat := 3) : Flow :=
  { key, plan, contentType, maxAttempts }

/-- How many calls the flow makes at most: each part, the create, the complete, a check and an
abort, each up to `maxAttempts` times. -/
def bound (f : Flow) : Nat := (f.plan.count + 4) * (f.maxAttempts + 1)

def Completed (f : Flow) (a : Option Answer) (etag : Option String) : Prop :=
  (∃ id m, f.phase = .completing id m ∧ a = some (.completed etag))
    ∨ ∃ m info tag, f.phase = .checking m ∧ a = some (.found info) ∧ etagOf m = some tag
      ∧ info.etag = some tag ∧ etag = some tag

def Settled (f : Flow) (a : Option Answer) : Prop :=
  f.phase = .creating
    ∨ (∃ id why, f.phase = .aborting id why none)
    ∨ (∃ id why sent, f.phase = .aborting id why sent ∧ a = some .deleted)
    ∨ ∃ m, f.phase = .checking m ∧ (a = some .missing ∨ ∃ info, a = some (.found info))

local macro "phases " h:ident : tactic => `(tactic| (
  unfold answer at $h:ident
  split at $h:ident
  all_goals try unfold onCreate at $h:ident
  all_goals try unfold onPart uploaded at $h:ident
  all_goals try unfold onComplete at $h:ident
  all_goals try unfold onCheck at $h:ident
  all_goals try unfold onAbort at $h:ident
  all_goals repeat' split at $h:ident
  all_goals try (unfold retry at $h:ident; split at $h:ident)
  all_goals try (simp_all [moveTo, Settled, Completed]; done)))

theorem answer_done {f : Flow} {a : Option Answer} {etag : Option String}
    (h : (f.answer a).phase = .done etag) : f.phase = .done etag ∨ Completed f a etag := by
  phases h
  rename_i m hp _ info hc
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hc
  obtain ⟨⟨tag, ht⟩, he⟩ := hc
  simp only [moveTo, Phase.done.injEq] at h
  exact .inr (.inr ⟨m, info, tag, hp, rfl, by rw [← he, ht], ht, by rw [← h, ht]⟩)

theorem answer_failed {f : Flow} {a : Option Answer} {why : String}
    (h : (f.answer a).phase = .failed why) : f.phase = .failed why ∨ Settled f a := by
  phases h

/-- The flow asks `HEAD` only when S3 said the upload is gone, after a Complete of the manifest
was sent. -/
theorem checking_gone {f : Flow} {a : Option Answer} {m : Manifest}
    (h : (f.answer a).phase = .checking m) :
    f.phase = .checking m ∨ ∃ id status, a = some (.refused status "NoSuchUpload")
      ∧ (f.phase = .completing id m ∨ ∃ why, f.phase = .aborting id why (some m)) := by
  phases h

/-- An abort carries a manifest only after a Complete of it was sent. -/
theorem aborting_sent {f : Flow} {a : Option Answer} {id why : String} {m : Manifest}
    (h : (f.answer a).phase = .aborting id why (some m)) :
    f.phase = .aborting id why (some m) ∨ f.phase = .completing id m := by
  phases h

/-- An abort carries no manifest only while parts are uploaded, before any Complete. -/
theorem aborting_unsent {f : Flow} {a : Option Answer} {id why : String}
    (h : (f.answer a).phase = .aborting id why none) :
    f.phase = .aborting id why none ∨ ∃ done, f.phase = .uploading id done := by
  phases h

/-- A run that ends `done` had a Complete answered `completed`, or a `HEAD` that answered the
ETag a Complete of its manifest gives. -/
theorem done_completed {f : Flow} {answers : List (Option Answer)} {etag : Option String}
    (hf : f.phase ≠ .done etag) (h : (answers.foldl answer f).phase = .done etag) :
    ∃ before a after, answers = before ++ a :: after
      ∧ Completed (before.foldl answer f) a etag := by
  induction answers generalizing f with
  | nil => exact absurd h hf
  | cons a rest ih =>
    by_cases hd : (f.answer a).phase = .done etag
    · exact ⟨[], a, rest, rfl, (answer_done hd).resolve_left hf⟩
    · obtain ⟨before, b, after, rfl, hc⟩ := ih hd h
      exact ⟨a :: before, b, after, rfl, hc⟩

/-- A run that ends `failed` had no Complete sent, or an abort answered, or a `HEAD` that did
not find the object after S3 said the upload is gone. -/
theorem failed_settled {f : Flow} {answers : List (Option Answer)} {why : String}
    (hf : f.phase ≠ .failed why) (h : (answers.foldl answer f).phase = .failed why) :
    ∃ before a after, answers = before ++ a :: after ∧ Settled (before.foldl answer f) a := by
  induction answers generalizing f with
  | nil => exact absurd h hf
  | cons a rest ih =>
    by_cases hd : (f.answer a).phase = .failed why
    · exact ⟨[], a, rest, rfl, (answer_failed hd).resolve_left hf⟩
    · obtain ⟨before, b, after, rfl, hc⟩ := ih hd h
      exact ⟨a :: before, b, after, rfl, hc⟩

end Flow

end Lanes.S3.Multipart
