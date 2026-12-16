/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Multipart
public import Lanes.Services.S3.Post
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.SigV4

/-!
The S3 client's IO: credentials read at each call from a source (`SigV4.Source`), the time to
sign with (`SigV4.now`), and calls made through `Http.Client.Pool` (or one-shot `Http.Client`).
What each answer means and what is signed live in pure `Lanes.Services.S3.Basic`. A multipart
upload (`S3.upload`) makes the calls `Multipart.Flow` decides, on a pooled connection.
-/

public section

namespace Lanes.S3

open Std Std.Async Http

/-- The wall clock, to the second, as a signature names it (`SigV4.now`). -/
def now : IO Civil.DateTime := SigV4.now

/-- The credentials of the moment and how long what is signed with them may last, from the
time it is signed, with that time: `none` when there are none, or less than a second of them is
left. -/
def signing (creds : SigV4.Source) (expiry : SigV4.Expiry) :
    IO (Option (SigV4.Credentials × SigV4.Expiry × Civil.DateTime)) := do
  let some (c, until_ms) ← creds.current | return none
  let ms ← Clock.wallMs
  let some e := expiryWithin expiry ms until_ms | return none
  return some (c, e, Civil.DateTime.ofUnix (ms / 1000))

/-- A presigned link (`S3.presign`), signed now with the source's credentials, for `expiry` or
until they expire, whichever is sooner. -/
def presignNow (b : Bucket) (creds : SigV4.Source) (method : Http.Method) (key : Key)
    (expiry : SigV4.Expiry) (contentType : Option String := none) : IO (Option String) := do
  let some (c, e, t) ← signing creds expiry | return none
  return some (presign b c t method key e contentType)

/-- A form for one upload (`S3.Post.form`), signed now with the source's credentials, its
policy ending at its own expiry or when they expire, whichever is sooner. -/
def Post.formNow (b : Bucket) (creds : SigV4.Source) (p : Post.Policy) : IO (Option Post.Form) := do
  let some (c, e, t) ← signing creds p.expiry | return none
  return some (Post.form b c t { p with expiry := e })

/-- Does `op` on `b`: what it came to (`SigV4.Outcome`). Uses `pool` when provided, otherwise a
one-shot HTTP call. Nothing is sent when the source gives no credentials. -/
def attempt (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) (pool : Option Client.Pool := none) :
    Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok creds =>
    let call := S3.call b creds (← now) op payload
    let resp ← match pool with
      | some p => observing (p.exchange call (some config.timeout_ms))
      | none => observing (Client.exchange call config)
    return SigV4.Outcome.ofClient (interpret op) resp

/-- Does `op` on `b`: the answer, or `none` when there is none, which says nothing about whether
it took effect (`attempt`). -/
def exchange (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) (pool : Option Client.Pool := none) : Async (Option Answer) :=
  SigV4.Outcome.answer? <$> attempt b creds op config payload pool

private def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut buf := ByteArray.emptyWithCapacity n
  let mut rem := n
  while rem > 0 do
    let want := min rem 65536
    let chunk ← h.read want.toUSize
    if chunk.isEmpty then break
    buf := buf ++ chunk
    rem := rem - chunk.size
  return buf

private def uploadPartWithRetry (b : Bucket) (creds : SigV4.Source) (key : Key)
    (uploadId : String) (num : PartNumber) (chunk : ByteArray) (digest : Option String)
    (config : Client.Config) (pool : Client.Pool) (maxAttempts backoff_ms backoff_max_ms : Nat)
    (initialAttempts : Nat := 0) :
    Async (Except String String) := do
  let limit := max 1 maxAttempts
  if initialAttempts ≥ limit then
    return .error "a part could not be uploaded"
  for offset in [0:limit - initialAttempts] do
    let attemptIdx := initialAttempts + offset
    if attemptIdx > 0 then
      let wait_ms := min backoff_max_ms (backoff_ms * 2 ^ min (attemptIdx - 1) 10)
      if 0 < wait_ms then Async.sleep (.ofNat wait_ms)
    let outcome ← attempt b creds (.uploadPart key uploadId num chunk digest) config (pool := some pool)
    match outcome.answer? with
    | some (.stored (some etag)) => return .ok etag
    | some (.stored none) => return .error "a part was stored with no ETag"
    | some (.refused status code) =>
      unless Multipart.Flow.transient (.refused status code) do
        return .error "a part was refused"
    | some .unreadable | none => pure ()
    | some _ => return .error "a part was refused"
  return .error "a part could not be uploaded"

/-- Recomputes missing part SHA-256 digests in bounded waves of `concurrency` so memory stays
bounded by one wave while aligning `digests` with the first `targetCount` parts. -/
private def fillMissingDigests (plan : Multipart.Plan) (concurrency : Multipart.Concurrency)
    (readWave : List Multipart.PartSpec → IO (Except String (List (Multipart.PartSpec × ByteArray))))
    (existing : List String) (targetCount : Nat) : IO (Except String (Array String)) := do
  let mut digests : Array String := (existing.take targetCount).toArray
  if digests.size < targetCount then
    let missingSpecs := (plan.parts.take targetCount).drop digests.size
    let missingWaves := Multipart.chunksOf concurrency.val
      (Nat.lt_of_lt_of_le (by decide) concurrency.property.1) missingSpecs
    for wave in missingWaves do
      match ← readWave wave with
      | .ok chunks =>
        for (_, chunk) in chunks do
          digests := digests.push (Base64.encode .std (Sha256.hash chunk))
      | .error why =>
        return .error why
  return .ok digests

private def uploadWithReader (b : Bucket) (creds : SigV4.Source) (flow : Multipart.Flow)
    (readWave : List Multipart.PartSpec → IO (Except String (List (Multipart.PartSpec × ByteArray))))
    (config : Client.Config) (backoff_ms backoff_max_ms : Nat)
    (pool : Option Client.Pool) (concurrency : Multipart.Concurrency) :
    Async Multipart.Phase := do
  let (activePool, ownedPool) ← match pool with
    | some p => pure (p, false)
    | none =>
      let perHostMax := max 8 concurrency.val
      pure (← Client.Pool.new { client := config, perHost := { max := perHostMax } }, true)
  try
    let mut f : Multipart.Flow := flow
    -- Phase 1: if starting in `.creating`, run CreateMultipartUpload via Flow.
    if f.phase matches .creating then
      for _ in [0:max 1 f.maxAttempts] do
        if f.phase matches .creating then
          let wait_ms := f.wait_ms backoff_ms backoff_max_ms
          if 0 < wait_ms then Async.sleep (.ofNat wait_ms)
          let outcome ← attempt b creds (.createUpload f.key f.contentType f.checksums)
            config (pool := some activePool)
          f := f.answer outcome.answer?
        else break
    -- Phase 2: if in `.uploading`, upload remaining parts in bounded parallel waves.
    if let .uploading id done := f.phase then
      let remaining := f.plan.parts.drop done.length
      let batches := Multipart.chunksOf concurrency.val
        (Nat.lt_of_lt_of_le (by decide) concurrency.property.1) remaining
      let mut doneParts : Array (PartNumber × String) := done.reverse.toArray
      let mut abortReason : Option String := none
      let mut digests : Array String := #[]
      if f.checksums then
        match ← fillMissingDigests f.plan concurrency readWave f.digests done.length with
        | .ok ds => digests := ds
        | .error why => abortReason := some why
      let mut firstPendingAttempts : Nat := f.attempts
      if abortReason.isNone then
        for wave in batches do
          let waveChunks ← match ← readWave wave with
            | .ok cs => pure cs
            | .error why =>
              abortReason := some why
              break
          let prepared := waveChunks.map fun (spec, chunk) =>
            let digest := if f.checksums then some (Base64.encode .std (Sha256.hash chunk)) else none
            (spec, chunk, digest)
          let mut tasks : Array (Multipart.PartSpec × Option String × AsyncTask (Except String String)) := #[]
          for (spec, chunk, digest) in prepared do
            let initAtt := firstPendingAttempts
            firstPendingAttempts := 0
            let task ← (uploadPartWithRetry b creds f.key id spec.number chunk digest
              config activePool f.maxAttempts backoff_ms backoff_max_ms initAtt).asTask
            tasks := tasks.push (spec, digest, task)
          let mut waveErr : Option String := none
          for (spec, digest, task) in tasks do
            let res ← match ← observing (await task) with
              | .ok r => pure r
              | .error e => pure (.error (toString e))
            match res with
            | .ok etag =>
              doneParts := doneParts.push (spec.number, etag)
              if let some d := digest then digests := digests.push d
            | .error why =>
              if waveErr.isNone then waveErr := some why
          if let some why := waveErr then
            abortReason := some why
            break
      let digestsList := digests.toList
      f := match abortReason with
        | some why => { f with phase := .aborting id why none, attempts := 0, digests := digestsList }
        | none =>
          match Manifest.of? doneParts.toList with
          | some m => { f with phase := .completing id m, attempts := 0, digests := digestsList }
          | none => { f with phase := .aborting id "the parts are out of order" none, attempts := 0, digests := digestsList }
    -- If resuming directly in `.completing` or `.checking` with missing cached digests,
    -- recompute them in bounded waves so Complete / HEAD verification stays aligned.
    if f.checksums && f.digests.length < f.plan.parts.length then
      match f.phase with
      | .completing id _ =>
        match ← fillMissingDigests f.plan concurrency readWave f.digests f.plan.parts.length with
        | .ok ds => f := { f with digests := ds.toList }
        | .error why => f := { f with phase := .aborting id why none, attempts := 0 }
      | .checking _ =>
        match ← fillMissingDigests f.plan concurrency readWave f.digests f.plan.parts.length with
        | .ok ds => f := { f with digests := ds.toList }
        | .error why => return .unknown why
      | .creating | .uploading .. | .aborting .. | .done _ | .failed _ | .unknown _ => pure ()
    -- Phase 3: finish any pending `.completing`, `.checking`, or `.aborting` via Flow.
    for _ in [0:f.bound] do
      let some step := f.next | break
      let wait_ms := f.wait_ms backoff_ms backoff_max_ms
      if 0 < wait_ms then Async.sleep (.ofNat wait_ms)
      let outcome ← attempt b creds (f.op .empty step) config (pool := some activePool)
      f := f.answer outcome.answer?
    return f.phase
  finally
    if ownedPool then activePool.close

/-- Uploads `body` to `key` in parts, as `flow` says, on a keep-alive `Http.Client.Pool` (made
and closed here when none is given): parts are uploaded in bounded parallel waves of up to
`concurrency` parts (`Multipart.Plan.batches`), each part hashed once when `flow.checksums` is
enabled, aborting cleanly on part failure and completing with parts in ascending `PartNumber`
order. Preserves progress if `flow` is already past `.creating`. Returns where `flow` ended. -/
def upload (b : Bucket) (creds : SigV4.Source) (flow : Multipart.Flow) (body : ByteArray)
    (config : Client.Config := {}) (backoff_ms : Nat := 100) (backoff_max_ms : Nat := 2000)
    (pool : Option Client.Pool := none)
    (concurrency : Multipart.Concurrency := Multipart.Concurrency.default) : Async Multipart.Phase := do
  if body.size != flow.plan.size then
    return .failed s!"upload body size {body.size} does not match plan size {flow.plan.size}"
  let readWave (wave : List Multipart.PartSpec) :
      IO (Except String (List (Multipart.PartSpec × ByteArray))) :=
    pure (.ok (wave.map fun spec => (spec, body.extract spec.first spec.stop)))
  uploadWithReader b creds flow readWave config backoff_ms backoff_max_ms pool concurrency

/-- Streams a file at `path` directly from disk into a multipart upload on `b` at `key`, reading
at most one wave (`concurrency` × `partSize`) into memory at a time rather than loading the entire
file into RAM. Aborts cleanly if reading or uploading any part fails. -/
def uploadFile (b : Bucket) (creds : SigV4.Source) (key : Key) (path : System.FilePath)
    (contentType : Option String := none) (config : Client.Config := {})
    (maxAttempts : Nat := 3) (checksums : Bool := true)
    (backoff_ms : Nat := 100) (backoff_max_ms : Nat := 2000)
    (pool : Option Client.Pool := none)
    (concurrency : Multipart.Concurrency := Multipart.Concurrency.default)
    (partSize : Option Multipart.PartSize := none) : Async Multipart.Phase := do
  let fileMeta ← match ← (path.metadata).toBaseIO with
    | .ok m => pure m
    | .error e => return .failed s!"could not stat upload file: {e}"
  let size := fileMeta.byteSize.toNat
  let plan ← match partSize with
    | some ps =>
      match Multipart.Plan.of? size ps with
      | some p => pure p
      | none => return .failed s!"file size {size} exceeds max multipart parts for part size {ps.val}"
    | none =>
      if h : size ≤ Multipart.maxObject_bytes then
        pure (Multipart.Plan.auto size h)
      else
        return .failed s!"file size {size} exceeds S3 max object size {Multipart.maxObject_bytes}"
  let handle ← match ← (IO.FS.Handle.mk path .read).toBaseIO with
    | .ok h => pure h
    | .error e => return .failed s!"could not open upload file: {e}"
  let flow := Multipart.Flow.start key plan contentType maxAttempts checksums
  let readWave (wave : List Multipart.PartSpec) :
      IO (Except String (List (Multipart.PartSpec × ByteArray))) := do
    let mut out : Array (Multipart.PartSpec × ByteArray) := #[]
    for spec in wave do
      let expected := spec.stop - spec.first
      let chunk ← match ← (readExact handle expected).toBaseIO with
        | .ok c => pure c
        | .error e => return .error s!"failed reading upload file: {e}"
      if chunk.size != expected then
        return .error s!"upload file truncated: expected {expected} bytes, got {chunk.size}"
      if spec.number.val == plan.count then
        let extra ← match ← (handle.read 1).toBaseIO with
          | .ok b => pure b
          | .error e => return .error s!"failed verifying upload file EOF: {e}"
        if extra.size > 0 then
          return .error "upload file grew during upload"
      out := out.push (spec, chunk)
    return .ok out.toList
  uploadWithReader b creds flow readWave config backoff_ms backoff_max_ms pool concurrency

/-- Streams an object from `b` at `key` chunk by chunk into `onChunk` without buffering the full
body in memory (bounded by `maxBytes`). Requires `200` for full downloads and `206` with a single
`Content-Range: bytes <first>-<last>/<total|*>` header matching `range` (with `first ≤ last` and,
when `Content-Length` is present, matching `last - first + 1`) for ranged downloads, and verifies
that the streamed byte count equals `last - first + 1` before returning `.answered (.found info)`;
on mismatch, truncation, or error returns `.unreadable` or the interpreted S3 error. -/
def downloadStream (b : Bucket) (creds : SigV4.Source) (key : Key)
    (onChunk : ByteArray → Async Unit) (range : Option Range := none)
    (config : Client.Config := {}) (maxBytes : Nat := Multipart.maxObject_bytes) :
    Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok c =>
    let op := Op.get key range
    let call := S3.call b c (← now) op .signed
    let headCheck ← IO.mkRef (none : Option (Option Nat))
    let written ← IO.mkRef 0
    let onHead (status : Nat) (headers : List (String × String)) : Async Bool := do
      let checked := validateDownloadHead range status headers
      headCheck.set checked
      return checked.isSome
    let countChunk (chunk : ByteArray) : Async Unit := do
      unless chunk.isEmpty do
        let prev ← written.get
        let next := prev + chunk.size
        written.set next
        let overflow : Bool := match ← headCheck.get with
          | some (some expected) => decide (next > expected)
          | some none => false
          | none => true
        unless overflow do
          onChunk chunk
    let resp ← observing (Client.exchangeStream call config maxBytes onHead countChunk)
    let headResult ← headCheck.get
    let total ← written.get
    let interpretStreamed (r : Response) : Answer :=
      match headResult with
      | some expected =>
        let countOk := match expected with
          | some n => total == n
          | none => true
        if countOk then
          .found {
            size := total
            etag := r.headers.lookup "etag"
            contentType := r.headers.lookup "content-type"
            lastModified := r.headers.lookup "last-modified"
            checksum := r.headers.lookup "x-amz-checksum-sha256" }
        else .unreadable
      | none =>
        if r.status == 200 || r.status == 206 then .unreadable
        else interpret op r
    return SigV4.Outcome.ofClient interpretStreamed resp

private def openUniqueTemp (path : System.FilePath) : IO (System.FilePath × IO.FS.Handle) := do
  let mut lastErr : Option IO.Error := none
  for _ in [0:8] do
    let suffix := Bytes.hex (← IO.getRandomBytes 16)
    let tmpPath : System.FilePath := ⟨s!"{path}.part.{suffix}"⟩
    match ← (IO.FS.Handle.mk tmpPath .writeNew).toBaseIO with
    | .ok h => return (tmpPath, h)
    | .error e =>
      if e matches .alreadyExists .. then
        lastErr := some e
      else
        throw e
  throw (lastErr.getD (IO.userError s!"could not create unique temp file for {path}"))

/-- Downloads an object from `b` at `key` to `path` on disk without buffering the full object in
memory (bounded by `maxBytes`). Streams into a uniquely named exclusive sibling temporary file
(`.writeNew`), flushes, and atomically renames it to `path` on success; on any failure (including
flush or rename), removes the temporary file and leaves any pre-existing file at `path` intact. -/
def downloadToFile (b : Bucket) (creds : SigV4.Source) (key : Key) (path : System.FilePath)
    (range : Option Range := none) (config : Client.Config := {})
    (maxBytes : Nat := Multipart.maxObject_bytes) : Async (SigV4.Outcome Answer) := do
  let tmpPathRef ← IO.mkRef (none : Option System.FilePath)
  let handleRef ← IO.mkRef (none : Option IO.FS.Handle)
  let committedRef ← IO.mkRef false
  let ensureHandle : IO IO.FS.Handle := do
    if let some h ← handleRef.get then return h
    let (tp, h) ← openUniqueTemp path
    tmpPathRef.set (some tp)
    handleRef.set (some h)
    return h
  try
    let outcome ← downloadStream b creds key
      (fun chunk => do
        let h ← ensureHandle
        h.write chunk)
      range config maxBytes
    if let .answered (.found info) := outcome then
      match ← (do
        let h ← ensureHandle
        h.flush
        handleRef.set none
        match ← tmpPathRef.get with
        | some tp => IO.FS.rename tp path
        | none => throw (IO.userError "missing temporary download file")).toBaseIO with
      | .ok () =>
        committedRef.set true
        return .answered (.found info)
      | .error e =>
        return .unanswered (.broken s!"failed committing downloaded file: {e}")
    else
      return outcome
  finally
    handleRef.set none
    let tmp? ← tmpPathRef.get
    let committed ← committedRef.get
    if let some tp := tmp? then
      if !committed then
        discard (IO.FS.removeFile tp).toBaseIO

/-- A pooled S3 client owning an `Http.Client.Pool` for connection reuse across calls and uploads. -/
structure Client where
  bucket : Bucket
  creds : SigV4.Source
  pool : Http.Client.Pool

namespace Client

def new (bucket : Bucket) (creds : SigV4.Source) (config : Http.Client.PoolConfig := {}) :
    BaseIO Client := do
  return { bucket, creds, pool := ← Http.Client.Pool.new config }

def close (c : Client) : Async Unit :=
  c.pool.close

def attempt (c : Client) (op : Op) (payload : Payload := .signed) : Async (SigV4.Outcome Answer) :=
  S3.attempt c.bucket c.creds op c.pool.config.client payload (pool := some c.pool)

def exchange (c : Client) (op : Op) (payload : Payload := .signed) : Async (Option Answer) :=
  S3.exchange c.bucket c.creds op c.pool.config.client payload (pool := some c.pool)

def upload (c : Client) (flow : Multipart.Flow) (body : ByteArray)
    (backoff_ms : Nat := 100) (backoff_max_ms : Nat := 2000)
    (concurrency : Multipart.Concurrency := Multipart.Concurrency.default) : Async Multipart.Phase :=
  S3.upload c.bucket c.creds flow body c.pool.config.client backoff_ms backoff_max_ms
    (pool := some c.pool) (concurrency := concurrency)

def uploadFile (c : Client) (key : Key) (path : System.FilePath)
    (contentType : Option String := none) (maxAttempts : Nat := 3) (checksums : Bool := true)
    (backoff_ms : Nat := 100) (backoff_max_ms : Nat := 2000)
    (concurrency : Multipart.Concurrency := Multipart.Concurrency.default)
    (partSize : Option Multipart.PartSize := none) : Async Multipart.Phase :=
  S3.uploadFile c.bucket c.creds key path contentType c.pool.config.client maxAttempts checksums
    backoff_ms backoff_max_ms (pool := some c.pool) (concurrency := concurrency) (partSize := partSize)

def downloadStream (c : Client) (key : Key) (onChunk : ByteArray → Async Unit)
    (range : Option Range := none) (maxBytes : Nat := Multipart.maxObject_bytes) :
    Async (SigV4.Outcome Answer) :=
  S3.downloadStream c.bucket c.creds key onChunk range c.pool.config.client maxBytes

def downloadToFile (c : Client) (key : Key) (path : System.FilePath)
    (range : Option Range := none) (maxBytes : Nat := Multipart.maxObject_bytes) :
    Async (SigV4.Outcome Answer) :=
  S3.downloadToFile c.bucket c.creds key path range c.pool.config.client maxBytes

end Client
end Lanes.S3
