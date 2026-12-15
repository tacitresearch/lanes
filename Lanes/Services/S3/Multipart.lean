/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Basic
public import Lanes.Lib.Crypto.Md5
public import Lanes.Lib.Crypto.Sha256
public import Lanes.Lib.Encoding.Base64

/-!
A multipart upload, for an object too large for one request or one that should survive a part
lost: S3 takes up to 10,000 parts of 5 MiB to 5 GiB each, the last of any size, and makes the
object of the parts a CompleteMultipartUpload lists, in order.

`Plan` cuts a body into parts S3 takes: every part but the last of the part size, at least
5 MiB, no more than 10,000, and together the whole body in order (`Plan.count_le`,
`Plan.range_full`, `Plan.range_next`, `Plan.range_last`). `Flow` is an upload from the server, a
pure machine: what to send next (`Flow.next`) and what an answer, or none, does (`Flow.answer`).
It makes a call again, up to `maxAttempts` times, only when it had no answer or one that may
pass (`Flow.again_transient`), aborts an upload it gives up on, and makes no call past `bound`
(`Flow.reaches_bound`). It ends `failed` only when no Complete was sent, or only a first one,
which S3 refused for good and so made nothing (`Flow.failed_unsent`). After one that may take
effect, no answer to the abort says that it took none, so it asks the object's `HEAD`: the
ETag a Complete of its parts gives is `done` (`Flow.done_completed`), and anything else is
`unknown`. `S3.upload` (`Lanes/Services/S3/IO/Client.lean`) only performs it. It is model-checked
(`LanesTests/Multipart.lean`) against `Lanes.Multipart`'s model of the store
(`Lanes/Services/S3/MultipartModel.lean`).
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

/-- The most parts uploaded in parallel at once. -/
def concurrency_max : Nat := 16

/-- Bounded concurrency for parallel multipart uploads: 1 to `concurrency_max` (16). -/
abbrev Concurrency := {n : Nat // 1 ≤ n ∧ n ≤ concurrency_max}

def Concurrency.of? (n : Nat) : Option Concurrency :=
  if h : 1 ≤ n ∧ n ≤ concurrency_max then some ⟨n, h⟩ else none

def Concurrency.default : Concurrency := ⟨4, by decide⟩

/-- Configuration for running a multipart upload: bounded concurrency and retry backoff. -/
structure UploadConfig where
  concurrency : Concurrency := Concurrency.default
  backoff_ms : Nat := 100
  backoff_max_ms : Nat := 2000
  deriving DecidableEq, Repr

/-- A planned part: 1-indexed `PartNumber` and byte slice `[first, stop)`. -/
structure PartSpec where
  number : PartNumber
  first : Nat
  stop : Nat
  deriving DecidableEq, Repr, Hashable

/-- Splits `xs` into contiguous non-empty waves of at most `n` elements. -/
def chunksOf {α : Type} (n : Nat) (hn : 0 < n) : List α → List (List α)
  | [] => []
  | x :: rest => (x :: rest).take n :: chunksOf n hn ((x :: rest).drop n)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem chunksOf_flatten {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ xs : List α, (chunksOf n hn xs).flatten = xs
  | [] => by simp [chunksOf]
  | x :: rest => by
    rw [chunksOf, List.flatten_cons, chunksOf_flatten n hn ((x :: rest).drop n)]
    exact List.take_append_drop n (x :: rest)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

theorem chunksOf_bounds {α : Type} (n : Nat) (hn : 0 < n) :
    ∀ xs : List α, ∀ b ∈ chunksOf n hn xs, 1 ≤ b.length ∧ b.length ≤ n
  | [], _, hb => by simp [chunksOf] at hb
  | x :: rest, b, hb => by
    rw [chunksOf, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · simp only [List.length_take, List.length_cons]
      omega
    · exact chunksOf_bounds n hn ((x :: rest).drop n) b hb'
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

namespace Plan

/-- Every part of the plan, 1-indexed in ascending order, with its byte slice `[first, stop)`. -/
def parts (p : Plan) : List PartSpec :=
  (List.finRange p.count).map fun i =>
    let (first, stop) := p.range i.val
    let num : PartNumber := ⟨i.val + 1, by
      have hlt := i.isLt
      have hle := p.count_le
      simp only [maxParts] at hle
      omega⟩
    { number := num, first, stop }

theorem parts_length (p : Plan) : p.parts.length = p.count := by
  simp [parts]

theorem parts_nonempty (p : Plan) : p.parts ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [parts_length] at hlen
  simp only [count, List.length_nil] at hlen
  omega

theorem parts_le_maxParts (p : Plan) : p.parts.length ≤ maxParts := by
  rw [parts_length]
  exact p.count_le

theorem parts_numbers (p : Plan) :
    p.parts.map (·.number.val) = (List.range p.count).map (· + 1) := by
  refine List.ext_getElem (by simp [parts]) fun i h1 h2 => ?_
  simp [parts]

theorem parts_ascending (p : Plan) : (p.parts.map (·.number.val)).Pairwise (· < ·) := by
  rw [parts_numbers, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => Nat.add_lt_add_right h 1

/-- Partitions `p.parts` into bounded parallel waves of size at most `c.val`. -/
def batches (p : Plan) (c : Concurrency) : List (List PartSpec) :=
  chunksOf c.val (Nat.lt_of_lt_of_le (by decide) c.property.1) p.parts

/-- Every planned part appears in `batches` once, in ascending 1-indexed order. -/
theorem batches_flatten (p : Plan) (c : Concurrency) : (p.batches c).flatten = p.parts :=
  chunksOf_flatten c.val _ p.parts

/-- Every wave in `batches` is non-empty and bounded by both `c.val` and `concurrency_max`. -/
theorem batches_bound (p : Plan) (c : Concurrency) :
    ∀ b ∈ p.batches c, 1 ≤ b.length ∧ b.length ≤ c.val ∧ b.length ≤ concurrency_max := by
  intro b hb
  obtain ⟨h1, h2⟩ := chunksOf_bounds c.val _ p.parts b hb
  exact ⟨h1, h2, Nat.le_trans h2 c.property.2⟩

/-- The flattened waves carry strictly ascending 1-indexed part numbers. -/
theorem batches_numbers (p : Plan) (c : Concurrency) :
    ((p.batches c).flatten.map (·.number.val)).Pairwise (· < ·) := by
  rw [batches_flatten]
  exact p.parts_ascending

/-- The total number of parts across all waves never exceeds `maxParts`. -/
theorem batches_count_le (p : Plan) (c : Concurrency) :
    (p.batches c).flatten.length ≤ maxParts := by
  rw [batches_flatten]
  exact p.parts_le_maxParts

end Plan

-- Stores differ in whether an ETag is quoted and in the case of its hex.
private def bareEtag (etag : String) : String := (etag.replace "\"" "").toLower

-- S3's ETag of a multipart object is the MD5 of its parts' MD5s, then `-` and their number.
@[no_expose] def etagOf (m : Manifest) : Option String := do
  let digests ← m.val.mapM fun (_, etag) => Bytes.unhex? (bareEtag etag)
  return "\"" ++ Bytes.hex (Md5.hash (digests.foldl (· ++ ·) .empty)) ++ "-"
    ++ toString m.val.length ++ "\""

/-- What the flow sends next. -/
inductive Step where
  | create
  /-- Part `number`, the bytes from `first` to before `stop`. -/
  | part (uploadId : String) (number : PartNumber) (first stop : Nat)
  | complete (uploadId : String) (manifest : Manifest)
  | abort (uploadId : String)
  /-- After a Complete, and whatever the abort was answered: is its object there? -/
  | check
  deriving DecidableEq, Repr, Hashable

inductive Phase where
  | creating
  /-- The parts answered so far, from the first, with their ETags. -/
  | uploading (uploadId : String) (done : List (PartNumber × String))
  | completing (uploadId : String) (manifest : Manifest)
  /-- A Complete of `manifest` was sent, and the upload aborted, gone or given up on. -/
  | checking (manifest : Manifest)
  /-- `sent`: the manifest of a Complete sent that may take effect. -/
  | aborting (uploadId : String) (why : String) (sent : Option Manifest)
  | done (etag : Option String)
  /-- No Complete of the upload was sent, or one only, which S3 refused for good. -/
  | failed (why : String)
  /-- A Complete was sent, and nothing showed its object: it may be made yet. -/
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
  /-- Each part's SHA-256 in base64, in order, sent with it; none sends no checksum. -/
  digests : List String := []
  /-- Whether `checksummed` fills `digests`: `false` for a store that refuses `x-amz-checksum-*`. -/
  checksums : Bool := true
  deriving DecidableEq, Repr, Hashable

-- A multipart object's SHA-256 on S3 is the SHA-256 of its parts' digests, then `-` and their number.
def composite (digests : List String) : Option String := do
  if digests.isEmpty then none
  let raw ← digests.mapM fun d => Base64.decode .std d
  return Base64.encode .std (Sha256.hash (raw.foldl (· ++ ·) .empty))

namespace Flow

def checksummed (f : Flow) (body : ByteArray) : Flow :=
  if f.checksums then
    { f with digests := (List.range f.plan.count).map fun i =>
        let (first, stop) := f.plan.range i
        Base64.encode .std (Sha256.hash (body.extract first stop)) }
  else f

@[no_expose] def confirms (f : Flow) (m : Manifest) (info : Info) : Bool :=
  let byChecksum := match info.checksum, composite f.digests with
    | some c, some d => f.digests.length == m.val.length
        && (c == d || c == d ++ "-" ++ toString f.digests.length)
    | some _, none | none, _ => false
  let byEtag := match info.etag, etagOf m with
    | some e, some t => bareEtag e == bareEtag t
    | some _, none | none, _ => false
  byChecksum || byEtag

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
  | .create => .createUpload f.key f.contentType (!f.digests.isEmpty)
  | .part id n first stop => .uploadPart f.key id n (body.extract first stop) f.digests[n.val - 1]?
  | .complete id m => .completeUpload f.key id m f.digests
  | .abort id => .abortUpload f.key id
  | .check => .head f.key (!f.digests.isEmpty)

/-- The call now due failed: made again, or given up on, to `otherwise`. -/
def retry (f : Flow) (otherwise : Phase) : Flow :=
  if f.attempts + 1 < f.maxAttempts then { f with attempts := f.attempts + 1 }
  else { f with phase := otherwise, attempts := 0 }

private def moveTo (f : Flow) (phase : Phase) : Flow := { f with phase, attempts := 0 }

/-- An error S3 may give for a call that may succeed if made again: a credential that expired is
read again for the next call. -/
def transient : Answer → Bool
  | .refused status code => status == 200 || status == 429 || 500 ≤ status
    || code ∈ ["SlowDown", "RequestTimeout", "OperationAborted", "ExpiredToken"]
  | .unreadable => true
  | .stored _ | .object .. | .found _ | .deleted | .listed _ | .started _ | .completed _
  | .parts _ | .missing => false

@[no_expose] def uploaded (f : Flow) (id : String) (done : List (PartNumber × String)) : Flow :=
  if done.length < f.plan.count then f.moveTo (.uploading id done)
  else match Manifest.of? done.reverse with
    | some m => f.moveTo (.completing id m)
    | none => f.moveTo (.aborting id "the parts are out of order" none)

private def onCreate (f : Flow) : Option Answer → Flow
  | some (.started id) => f.moveTo (.uploading id [])
  | some (.refused status code) =>
    if transient (.refused status code) then f.retry (.failed "the upload could not begin")
    else f.moveTo (.failed "the upload was refused")
  | some .unreadable | none => f.retry (.failed "the upload could not begin")
  | some (.stored _) | some (.object ..) | some (.found _) | some .deleted | some (.listed _)
  | some (.completed _) | some (.parts _) | some .missing => f.moveTo (.failed "the upload was refused")

private def onPart (f : Flow) (id : String) (done : List (PartNumber × String)) : Option Answer → Flow
  | some (.stored (some etag)) =>
    match PartNumber.of? (done.length + 1) with
    | some n => f.uploaded id ((n, etag) :: done)
    | none => f.moveTo (.aborting id "too many parts" none)
  | some (.refused status code) =>
    if transient (.refused status code) then f.retry (.aborting id "a part could not be uploaded" none)
    else f.moveTo (.aborting id "a part was refused" none)
  | some .unreadable | none => f.retry (.aborting id "a part could not be uploaded" none)
  | some (.stored none) => f.moveTo (.aborting id "a part was stored with no ETag" none)
  | some (.object ..) | some (.found _) | some .deleted | some (.listed _) | some (.started _)
  | some (.completed _) | some (.parts _) | some .missing => f.moveTo (.aborting id "a part was refused" none)

private def onComplete (f : Flow) (id : String) (m : Manifest) : Option Answer → Flow
  | some (.completed etag) => f.moveTo (.done etag)
  | some (.refused _ "NoSuchUpload") => f.moveTo (.checking m)
  | some (.refused status code) =>
    if transient (.refused status code) then f.retry (.aborting id "Complete was not answered" m)
    else if f.attempts == 0 && 400 ≤ status && status < 500 then
      f.moveTo (.aborting id "Complete was refused" none)
    else f.moveTo (.aborting id "Complete was refused" m)
  | some .unreadable | none => f.retry (.aborting id "Complete was not answered" m)
  | some (.stored _) | some (.object ..) | some (.found _) | some .deleted | some (.listed _)
  | some (.started _) | some (.parts _) | some .missing =>
    f.moveTo (.aborting id "Complete was refused" m)

private def onCheck (f : Flow) (m : Manifest) : Option Answer → Flow
  | some (.found info) =>
    f.moveTo (if f.confirms m info then .done info.etag
      else .unknown "a Complete was sent, and the object there is another")
  | some .missing => f.moveTo (.unknown "a Complete was sent, and no object is there")
  | some (.refused status code) =>
    if transient (.refused status code) then f.retry (.unknown "the object could not be checked")
    else f.moveTo (.unknown "a Complete was sent, and the check was refused")
  | some .unreadable | none => f.retry (.unknown "the object could not be checked")
  | some (.stored _) | some (.object ..) | some .deleted | some (.listed _) | some (.started _)
  | some (.completed _) | some (.parts _) =>
    f.moveTo (.unknown "a Complete was sent, and the check was refused")

private def abortAgain (f : Flow) (why : String) : Option Manifest → Flow
  | some m => f.retry (.checking m)
  | none => f.retry (.failed (why ++ "; the abort was not confirmed"))

private def abortRefused (f : Flow) (why : String) : Option Manifest → Flow
  | some m => f.moveTo (.checking m)
  | none => f.moveTo (.failed (why ++ "; the abort was refused"))

private def onAbort (f : Flow) (why : String) (sent : Option Manifest) : Option Answer → Flow
  | some .deleted | some (.refused _ "NoSuchUpload") =>
    match sent with
    | some m => f.moveTo (.checking m)
    | none => f.moveTo (.failed why)
  | some (.refused status code) =>
    if transient (.refused status code) then f.abortAgain why sent
    else f.abortRefused why sent
  | some .unreadable | none => f.abortAgain why sent
  | some (.stored _) | some (.object ..) | some (.found _) | some (.listed _) | some (.started _)
  | some (.completed _) | some (.parts _) | some .missing => f.abortRefused why sent

/-- What the flow does with the answer to the call `next` gave, or with none by its deadline. -/
@[no_expose] def answer (f : Flow) (a : Option Answer) : Flow :=
  match f.phase with
  | .creating => f.onCreate a
  | .uploading id done => f.onPart id done a
  | .completing id m => f.onComplete id m a
  | .checking m => f.onCheck m a
  | .aborting _ why sent => f.onAbort why sent a
  | .done _ | .failed _ | .unknown _ => f

/-- An upload of `size` bytes to `key`, cut as `Plan.auto` cuts it. -/
def start (key : Key) (plan : Plan) (contentType : Option String := none)
    (maxAttempts : Nat := 3) (checksums : Bool := true) : Flow :=
  { key, plan, contentType, maxAttempts, checksums }

/-- How long the flow waits before the call now due: nothing before a first attempt, then
`backoff_ms`, doubled with each attempt after it, up to `backoff_max_ms`. -/
def wait_ms (f : Flow) (backoff_ms backoff_max_ms : Nat) : Nat :=
  if f.attempts = 0 then 0 else min backoff_max_ms (backoff_ms * 2 ^ min (f.attempts - 1) 10)

theorem wait_ms_le (f : Flow) (backoff_ms backoff_max_ms : Nat) :
    f.wait_ms backoff_ms backoff_max_ms ≤ backoff_max_ms := by
  unfold wait_ms
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

/-- How many calls the flow makes at most: each part, the create, the complete, a check and an
abort, each up to `maxAttempts` times. -/
def bound (f : Flow) : Nat := (f.plan.count + 4) * max 1 f.maxAttempts

def Completed (f : Flow) (a : Option Answer) (etag : Option String) : Prop :=
  (∃ id m, f.phase = .completing id m ∧ a = some (.completed etag))
    ∨ ∃ m info, f.phase = .checking m ∧ a = some (.found info) ∧ f.confirms m info = true
      ∧ etag = info.etag

/-- A Complete that may take effect has been sent, or is the call now due. -/
def _root_.Lanes.S3.Multipart.Phase.sent : Phase → Bool
  | .completing .. | .checking _ | .aborting _ _ (some _) | .done _ | .unknown _ => true
  | .creating | .uploading .. | .aborting _ _ none | .failed _ => false

local macro "phases " h:ident : tactic => `(tactic| (
  unfold answer at $h:ident
  split at $h:ident
  all_goals try unfold onCreate at $h:ident
  all_goals try unfold onPart uploaded at $h:ident
  all_goals try unfold onComplete at $h:ident
  all_goals try unfold onCheck at $h:ident
  all_goals try unfold onAbort at $h:ident
  all_goals try unfold abortAgain at $h:ident
  all_goals try unfold abortRefused at $h:ident
  all_goals repeat' split at $h:ident
  all_goals try (unfold retry at $h:ident; split at $h:ident)
  all_goals try (simp_all [moveTo, Phase.sent, Completed]; done)))

theorem answer_done {f : Flow} {a : Option Answer} {etag : Option String}
    (h : (f.answer a).phase = .done etag) : f.phase = .done etag ∨ Completed f a etag := by
  phases h

/-- The flow asks `HEAD` only after a Complete of that manifest, or an abort that carries it. -/
theorem checking_sent {f : Flow} {a : Option Answer} {m : Manifest}
    (h : (f.answer a).phase = .checking m) :
    f.phase = .checking m ∨ (∃ id, f.phase = .completing id m)
      ∨ ∃ id why, f.phase = .aborting id why (some m) := by
  phases h

/-- An abort carries a manifest only after a Complete of it was sent. -/
theorem aborting_sent {f : Flow} {a : Option Answer} {id why : String} {m : Manifest}
    (h : (f.answer a).phase = .aborting id why (some m)) :
    f.phase = .aborting id why (some m) ∨ f.phase = .completing id m := by
  phases h

/-- An answer that refuses a Complete for good: S3's `4xx`, but `NoSuchUpload`. -/
def Rejects (a : Option Answer) : Prop :=
  ∃ status code, a = some (.refused status code) ∧ code ≠ "NoSuchUpload"
    ∧ transient (.refused status code) = false ∧ 400 ≤ status ∧ status < 500

/-- A flow stays `sent` but on the first Complete refused for good, which made nothing. -/
theorem answer_sent {f : Flow} {a : Option Answer} (h : f.phase.sent = true)
    (hs : (f.answer a).phase.sent = false) :
    (∃ id m, f.phase = .completing id m) ∧ f.attempts = 0 ∧ Rejects a := by
  phases hs
  all_goals
    rename_i hc ht ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    exact ⟨⟨_, _, by assumption⟩, ha.1.1, _, _, rfl, hc, by simpa using ht, ha.1.2, ha.2⟩

/-- A flow is `sent` from a Complete on and not before, so one that ends `unknown` sent one. -/
theorem answer_unsent {f : Flow} {a : Option Answer} (h : f.phase.sent = false)
    (hs : (f.answer a).phase.sent = true) :
    ∃ id m, (f.answer a).phase = .completing id m := by
  generalize hg : f.answer a = g at hs ⊢
  phases hg
  all_goals
    subst hg
    first
      | exact ⟨_, _, rfl⟩
      | simp_all [moveTo, Phase.sent]

/-- A `HEAD` that finds the object a Complete of the manifest makes ends the check `done`. -/
theorem check_confirmed {f : Flow} {m : Manifest} {info : Info} (hp : f.phase = .checking m)
    (hc : f.confirms m info = true) : (f.answer (some (.found info))).phase = .done info.etag := by
  simp [answer, onCheck, moveTo, hp, hc]

/-- The flow makes a call again only when it had no answer, or one that may pass. -/
theorem again_transient {f : Flow} {a : Option Answer} (h : (f.answer a).attempts = f.attempts + 1) :
    a = none ∨ ∃ a', a = some a' ∧ transient a' = true := by
  phases h
  all_goals simp_all [transient]

/-- An answer that may not pass moves the flow on from the call it answers. -/
theorem final_moves {f : Flow} {a : Answer} (hn : f.next ≠ none) (ht : transient a = false) :
    (f.answer (some a)).attempts = 0 := by
  generalize hg : f.answer (some a) = g
  phases hg
  all_goals subst hg
  all_goals simp_all [transient, next, moveTo]

/-- A run that ends `done` had a Complete answered `completed`, or a `HEAD` that found the object
a Complete of its manifest makes. -/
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

/-- A Complete is first sent from a flow not `sent`: from a `sent` one, it is sent again. -/
theorem completing_fresh {f : Flow} {a : Option Answer} {id : String} {m : Manifest}
    (h : f.phase.sent = true) (hc : (f.answer a).phase = .completing id m) :
    (f.answer a).attempts ≠ 0 := by
  generalize hg : f.answer a = g at hc ⊢
  phases hg
  all_goals subst hg; simp_all [moveTo]

/-- A run from a `sent` flow that ends no longer `sent` had its first Complete refused for good,
answered at once. -/
theorem foldl_sent {answers : List (Option Answer)} {f : Flow} (h : f.phase.sent = true)
    (hs : (answers.foldl answer f).phase.sent = false) :
    ∃ a rest, answers = a :: rest ∧ (∃ id m, f.phase = .completing id m) ∧ f.attempts = 0
      ∧ Rejects a := by
  induction answers generalizing f with
  | nil => simp_all
  | cons a rest ih =>
    by_cases ha : (f.answer a).phase.sent = true
    · obtain ⟨b, rest', -, ⟨id, m, hc⟩, h0, -⟩ := ih ha hs
      exact absurd h0 (completing_fresh h hc)
    · exact ⟨a, rest, rfl, answer_sent h (by simpa using ha)⟩

/-- A run that ends `failed` sent no Complete, but a first one refused for good at once, which
made nothing. -/
theorem failed_unsent {f : Flow} {before later : List (Option Answer)} {why : String}
    {id : String} {m : Manifest}
    (h : ((before ++ later).foldl answer f).phase = .failed why)
    (hnext : (before.foldl answer f).next = some (.complete id m)) :
    (before.foldl answer f).attempts = 0 ∧ ∃ a rest, later = a :: rest ∧ Rejects a := by
  rw [List.foldl_append] at h
  have hs : (before.foldl answer f).phase.sent = true := by
    unfold next at hnext
    split at hnext <;> simp_all [Phase.sent]
  obtain ⟨a, rest, hl, -, h0, hr⟩ := foldl_sent (answers := later) hs (by simp [h, Phase.sent])
  exact ⟨h0, a, rest, hl, hr⟩

/-- A run that sent a Complete, other than a first one refused for good at once, ends `done`,
`unknown`, or still due a call. -/
theorem sent_ends {f : Flow} {before later : List (Option Answer)} {id : String} {m : Manifest}
    (h : (before.foldl answer f).phase = .completing id m)
    (hkept : ∀ a rest, later = a :: rest → (before.foldl answer f).attempts = 0 → ¬ Rejects a)
    (hend : ((before ++ later).foldl answer f).next = none) :
    (∃ etag, ((before ++ later).foldl answer f).phase = .done etag)
      ∨ ∃ why, ((before ++ later).foldl answer f).phase = .unknown why := by
  have hs : ((before ++ later).foldl answer f).phase.sent = true := by
    rw [List.foldl_append]
    cases hn : (later.foldl answer (before.foldl answer f)).phase.sent
    · obtain ⟨a, rest, hl, -, h0, hr⟩ := foldl_sent (answers := later) (f := before.foldl answer f)
        (by simp [h, Phase.sent]) hn
      exact absurd hr (hkept a rest hl h0)
    · rfl
  generalize (before ++ later).foldl answer f = g at hs hend
  unfold next at hend
  split at hend <;> simp_all [Phase.sent]

/-- How many phases with a call a flow may still pass through after the one it is in. -/
def ahead (f : Flow) : Phase → Nat
  | .creating => f.plan.count + 3
  | .uploading _ done => f.plan.count - done.length + 2
  | .completing .. => 2
  | .aborting _ _ (some _) => 1
  | .aborting _ _ none | .checking _ | .done _ | .failed _ | .unknown _ => 0

/-- How many calls a flow has left at most: each phase still ahead, up to `maxAttempts` times. -/
def calls (f : Flow) : Nat :=
  match f.phase with
  | .done _ | .failed _ | .unknown _ => 0
  | .creating | .uploading .. | .completing .. | .aborting .. | .checking _ =>
    f.ahead f.phase * max 1 f.maxAttempts + (max 1 f.maxAttempts - f.attempts)

/-- The attempts of the call due are fewer than allowed, and the parts uploaded fewer than
planned. -/
def Within (f : Flow) : Prop :=
  f.attempts < max 1 f.maxAttempts ∧ ∀ id done, f.phase = .uploading id done → done.length < f.plan.count

private theorem moved {s s' t a : Nat} (ha : a < t) (hs : s' + 1 ≤ s) : s' * t + (t - 0) < s * t + (t - a) := by
  have := Nat.mul_le_mul_right t hs
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem moved0 {s t a : Nat} (ha : a < t) (hs : 1 ≤ s) : t < s * t + (t - a) := by
  have := Nat.mul_le_mul_right t hs
  rw [Nat.one_mul] at this
  omega

theorem calls_answer {f : Flow} {a : Option Answer} (hw : f.Within) (hn : f.next ≠ none) :
    (f.answer a).calls < f.calls ∧ (f.answer a).Within := by
  obtain ⟨ha, hu⟩ := hw
  have hm : f.maxAttempts ≤ max 1 f.maxAttempts := Nat.le_max_right _ _
  have h1 : 1 ≤ max 1 f.maxAttempts := Nat.le_max_left _ _
  have hcount : 1 ≤ f.plan.count := by simp only [Plan.count]; omega
  generalize hg : f.answer a = g
  phases hg
  all_goals subst hg
  all_goals simp_all [calls, ahead, Within, moveTo, next]
  all_goals generalize max 1 f.maxAttempts = t at *
  all_goals first
    | omega
    | (refine ⟨?_, ?_⟩ <;>
        first | omega | (apply moved <;> omega) | (apply moved0 <;> omega) | (intros; simp_all; omega))
    | (apply moved <;> omega)

theorem next_calls {f : Flow} (hw : f.Within) (hn : f.next ≠ none) : 0 < f.calls := by
  unfold calls
  split
  all_goals first
    | (simp_all [next]; done)
    | exact Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hw.1) (Nat.le_add_left _ _)

/-- Within `calls` answers, whatever they are, a flow reaches a phase with no call to make. -/
theorem reaches_calls {f : Flow} (hw : f.Within) {answers : List (Option Answer)}
    (h : f.calls ≤ answers.length) :
    ∃ k ≤ f.calls, ((answers.take k).foldl answer f).next = none := by
  induction answers generalizing f with
  | nil =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    cases hn : f.next with
    | none => simpa using hn
    | some _ => have := next_calls hw (by simp [hn]); simp at h; omega
  | cons a rest ih =>
    by_cases hn : f.next = none
    · exact ⟨0, Nat.zero_le _, by simpa using hn⟩
    · obtain ⟨hlt, hw'⟩ := calls_answer (a := a) hw hn
      obtain ⟨k, hk, hnext⟩ := ih hw' (by simp at h; omega)
      exact ⟨k + 1, by omega, by simpa using hnext⟩

/-- A flow from its start, its parts hashed, reaches a phase with no call to make within `bound`
answers: the loop of `S3.upload` is never cut short. -/
theorem reaches_bound (key : Key) (plan : Plan) (contentType : Option String) (maxAttempts : Nat)
    (checksums : Bool) (body : ByteArray) (answers : List (Option Answer))
    (h : (start key plan contentType maxAttempts checksums).bound ≤ answers.length) :
    ∃ k ≤ (start key plan contentType maxAttempts checksums).bound,
      ((answers.take k).foldl answer
        ((start key plan contentType maxAttempts checksums).checksummed body)).next = none := by
  generalize hf : (start key plan contentType maxAttempts checksums).checksummed body = f
  have hphase : f.phase = .creating ∧ f.attempts = 0 ∧ f.plan = plan ∧ f.maxAttempts = maxAttempts := by
    subst hf
    unfold checksummed
    split <;> simp [start]
  obtain ⟨hp, ha, hpl, hm⟩ := hphase
  have hle : f.calls ≤ (start key plan contentType maxAttempts checksums).bound := by
    simp only [calls, hp, ha, hpl, hm, start, ahead, bound, Nat.sub_zero]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨k, hk, hnext⟩ := reaches_calls (f := f)
    ⟨by rw [ha]; omega, by simp [hp]⟩ (Nat.le_trans hle h)
  exact ⟨k, Nat.le_trans hk hle, hnext⟩

end Flow

end Lanes.S3.Multipart
