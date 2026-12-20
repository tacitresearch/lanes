import Lanes.Check
import Lanes.Testing
import Lanes.Services.S3.Testing
import Mirror.Model
import Mirror.Serve

/-!
`lake test` for `examples/mirror`: the proofs built, then the router in `Loopback` against a fake
of the bucket that keeps the model's state (`Model.Rpc.Server.fake`), then the mirror served on a
port against the test kit's fake S3, and last the model check of requests through `Web.router` on
two instances, with restarts and calls the bucket does not answer.
-/

namespace Mirror.Tests

open Lanes Lanes.Http Lanes.Check Lanes.Testing Std.Async Mirror.Web

/-! ## `Loopback`, against a fake of the bucket -/

/-- `n` bytes. -/
def sized (n : Nat) : ByteArray := ⟨Array.replicate n 7⟩

/-- What the bucket holds: `a`, a file as large as the cache keeps and one a byte larger, and a file
as large as the mirror serves and one a byte larger. -/
def files : List (String × ByteArray) :=
  [("a", bytes "A"), ("big", sized cacheable_bytes), ("huge", sized (cacheable_bytes + 1)),
    ("full", sized file_max_bytes), ("large", sized (file_max_bytes + 1))]

/-- The bucket's answer to each call: none to the calls `down`, `refused` to the calls `refusing`,
and to the others the first answer the model allows, so the file its name holds, or `missing`. -/
def answering (down refusing : List Nat) (d : BucketState) (c : Rpc.Call MirrorCall) :
    Option MirrorReply :=
  if c.id ∈ down then none else if c.id ∈ refusing then some .refused else (bucketAnswers d c.id).head?

/-- The mirror in `Loopback`, its memory under `cfg`, the bucket holding `files`, leaving the calls
`down` unanswered and refusing the calls `refusing`. -/
def mirror (down : List Nat := []) (refusing : List Nat := []) (cfg : MemConfig := memConfig) :
    Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp :=
  let app := application cfg
  Loopback.ofUnit (app.router "") (Mem.held ((bucket files).fake (answering down refusing))) app.memory

/-- A name one byte longer than any key of S3. -/
def longName : String := String.ofList (List.replicate 1025 'x')

def cache? (r : Response) : Option String := r.header? "x-mirror-cache"

private def get (name : String) (h : Segment.Clean name := by decide) : Request :=
  Routes.file.request ⟨name, h⟩ ()

open Http.Loopback (fetch peek) in
/-- Each answer of the router in order, the bucket leaving calls 1, 2 and 3 unanswered. -/
def timeline : List (String × Bool) :=
  (mirror [1, 2, 3]).session do
    let start_ms ← peek (·.now_ms)
    let first ← fetch (get "a")
    let again ← fetch (get "a")
    let callsAfterHit ← peek (·.nextCall)
    let lost ← (List.replicate 3 (get "b")).mapM fetch
    let refused ← fetch (get "b")
    let callsWhileOpen ← peek (·.nextCall)
    let cachedWhileOpen ← fetch (get "a")
    let opened_ms := start_ms + get_ms + memConfig.breaker.open_ms
    Loopback.Session.atTime (opened_ms - 1)
    let stillOpen ← fetch (get "b")
    let callsStillOpen ← peek (·.nextCall)
    Loopback.Session.atTime opened_ms
    let tried ← fetch (get "b")
    let closed ← fetch (get "b")
    Loopback.Session.restart
    let fresh ← fetch (get "a")
    let now ← peek (·.now_ms)
    let calls ← peek (·.nextCall)
    return [ ("mirror: a file not in the cache is read from the bucket",
        first.status == 200 && first.body == bytes "A" && cache? first == some "miss"),
      ("mirror: a file asked for again is served from the cache, with no call",
        again.status == 200 && again.body == bytes "A" && cache? again == some "hit"
          && callsAfterHit == 1),
      ("mirror: a call the bucket does not answer is 504",
        lost.all (·.status == 504)),
      ("mirror: after 3 calls in a row unanswered, a request is refused (503) with no call",
        refused.status == 503 && callsWhileOpen == 4),
      ("mirror: while the breaker is open, a file in the cache is still served",
        cachedWhileOpen.status == 200 && cache? cachedWhileOpen == some "hit"),
      ("mirror: the breaker stays open until open_ms after the deadline of the call that opened it",
        stillOpen.status == 503 && callsStillOpen == 4),
      ("mirror: then one call tries the bucket, and its answer closes the breaker",
        tried.status == 404 && closed.status == 404),
      ("mirror: a restart empties the cache", fresh.status == 200 && cache? fresh == some "miss"
        && now == opened_ms && calls == 7) ]

def loopback : List (String × Bool) := Id.run do
  let some longSlug := Slug.ofString? longName
    | return [("mirror: the oversized S3 key is still a valid route capture", false)]
  let warm := (mirror.send (get "a")).1
  let before := (warm.atTime (warm.now_ms + memConfig.cache.ttl_ms - 1)).send (get "a")
  let expired := (warm.atTime (warm.now_ms + memConfig.cache.ttl_ms)).send (get "a")
  let atBound := (mirror.send (get "big")).1.send (get "big")
  let pastBound := (mirror.send (get "huge")).1.send (get "huge")
  let full := (mirror.send (get "full")).2
  let large := (mirror.send (get "large")).2
  let notKey :=
    let lb := ((mirror [0, 1, 2]).send (get "b")).1
    let lb := (lb.send (get "b")).1
    let (lb, long) := lb.send (Routes.file.request longSlug ())
    let callsAfterLong := lb.nextCall
    let lb := (lb.send (get "b")).1
    let (lb, after) := lb.send (get "b")
    (long, callsAfterLong, after, lb.nextCall)
  let refusals :=
    let lb := ((mirror [] [0, 1, 2]).send (get "b")).1
    let (lb, refused₂) := lb.send (get "b")
    let lb := (lb.send (get "b")).1
    let (lb, fourth) := lb.send (get "b")
    (refused₂, fourth, lb.nextCall)
  return timeline ++ [
    ("mirror: the cached file is fresh a millisecond before expiry",
      cache? before.2 == some "hit" && before.1.nextCall == 1),
    ("mirror: header names are case insensitive",
      (Answered.of { status := 200, headers := [("X-Mirror-Cache", "hit")] }).cache == some "hit"),
    ("mirror: a file is read from the bucket again once ttl_ms has passed",
      expired.2.status == 200 && cache? expired.2 == some "miss" && expired.1.nextCall == 2),
    ("mirror: a file of cacheable_bytes is kept in the cache",
      cache? atBound.2 == some "hit" && atBound.1.nextCall == 1),
    ("mirror: a file a byte larger is not", cache? pastBound.2 == some "miss" && pastBound.1.nextCall == 2),
    ("mirror: the bucket's model answers a file of file_max_bytes with it, and one a byte larger \
      refused (502)",
      full.status == 200 && full.body.size == file_max_bytes && large.status == 502),
    ("mirror: a name that is no key of the bucket is no file (404), with no call, and the breaker \
      is as it was",
      notKey.1.status == 404 && notKey.2.1 == 2 && notKey.2.2.1.status == 503 && notKey.2.2.2 == 3),
    ("mirror: the bucket's refusal is 502 and is an answer: three refusals leave the breaker closed",
      refusals.1.status == 502 && refusals.2.1.status == 404 && refusals.2.2 == 4) ]

/-! ## The memory's config, read from the environment -/

/-- The variables `setup` needs, then `extra`. -/
def vars (extra : Environment.Vars) : Environment.Vars :=
  [("S3_BUCKET", "files"), ("AWS_ACCESS_KEY_ID", "AKIDMIRROR"), ("AWS_SECRET_ACCESS_KEY", "secret")]
    ++ extra

/-- The memory's config `setup` reads with `extra` set, or none when it refuses them. -/
def memoryOf (extra : Environment.Vars) : Option MemConfig :=
  (Environment.read setup (vars extra)).toOption.map (·.memory)

/-- What `setup` reads of the memory's config, at and one past each bound, and the mirror served
under a config read from the environment. -/
def configured : List (String × Bool) :=
  let reads (name : String) (value : Nat) := (memoryOf [(name, toString value)]).isSome
  let noCache := (memoryOf [("MIRROR_CACHE_FILES", "0")]).getD memConfig
  let lb := (mirror (cfg := noCache)).send (get "a") |>.1
  let (lb, again) := lb.send (get "a")
  let callsNoCache := lb.nextCall
  let quick := (memoryOf [("MIRROR_BREAKER_FAILURES", "1")]).getD memConfig
  let lb := (mirror [0] (cfg := quick)).send (get "b") |>.1
  let (lb, refusedAfterOne) := lb.send (get "b")
  [ ("mirror config: with none of its variables set, the memory's config is memConfig",
      memoryOf [] == some memConfig),
    ("mirror config: a cache of 0 files keeps none, so a file asked for again is read again",
      noCache.cache.capacity == 0 && cache? again == some "miss" && callsNoCache == 2),
    ("mirror config: a breaker of 1 failure opens on the first call the bucket does not answer",
      quick.breaker.failures == 1 && refusedAfterOne.status == 503 && lb.nextCall == 1),
    ("mirror config: MIRROR_BREAKER_FAILURES is read from 1 to 100, and 0 and 101 are refused",
      reads "MIRROR_BREAKER_FAILURES" 1 && reads "MIRROR_BREAKER_FAILURES" 100
        && !reads "MIRROR_BREAKER_FAILURES" 0 && !reads "MIRROR_BREAKER_FAILURES" 101),
    ("mirror config: MIRROR_BREAKER_OPEN_MS is read from 1 to 600000, and 0 and 600001 are refused",
      reads "MIRROR_BREAKER_OPEN_MS" 1 && reads "MIRROR_BREAKER_OPEN_MS" 600_000
        && !reads "MIRROR_BREAKER_OPEN_MS" 0 && !reads "MIRROR_BREAKER_OPEN_MS" 600_001),
    ("mirror config: MIRROR_CACHE_FILES is read up to 4096, and 4097 is refused",
      reads "MIRROR_CACHE_FILES" 4096 && !reads "MIRROR_CACHE_FILES" 4097),
    ("mirror config: MIRROR_CACHE_TTL_MS is read up to 3600000, and 3600001 is refused",
      reads "MIRROR_CACHE_TTL_MS" 3_600_000 && !reads "MIRROR_CACHE_TTL_MS" 3_600_001) ]

/-! ## Served on a port, against a fake S3 -/

/-- The mirror served by `App.start` with no store, reading from `s3`: a file from the bucket and
then from the cache, a name no key can be and one the bucket holds nothing under, and, with S3
refusing, the breaker opening after three
refusals so that the fourth request makes no call. -/
def live : IO (List (String × Bool)) := do
  let creds : SigV4.Credentials := { accessKeyId := "AKIDMIRROR", secretAccessKey := ⟨"secret"⟩ }
  let s3 ← Testing.S3.Fake.start creds |>.block
  try
    let some key := S3.Key.of? "a" | return [("mirror served: `a` is a key", false)]
    let put ← (S3.exchange s3.bucket creds (.put key (bytes "A") none)).block
    Db.Store.withEmpty fun store => do
      let some setup := (Environment.read setup (vars [])).toOption
        | return [("mirror served: the environment is read", false)]
      let app := application setup.memory
      let server ← App.start app.writes (app.router "") store { port := 0 }
        (opts := { call := Serve.performCall s3.bucket creds }) (memory := app.memory)
      try
        let fetch (name : String) (h : Segment.Clean name := by decide) := Client.fetch server.port (get name h)
        let first ← fetch "a"
        let again ← fetch "a"
        let some longSlug := Slug.ofString? longName
          | return [("mirror: the oversized S3 key is still a valid route capture", false)]
        let noKey ← Client.fetch server.port (Routes.file.request longSlug ())
        let noObject ← fetch "b"
        let some largeKey := S3.Key.of? "large" | return [("mirror served: `large` is a key", false)]
        let some fullKey := S3.Key.of? "full" | return [("mirror served: `full` is a key", false)]
        let _ ← (S3.exchange s3.bucket creds (.put largeKey (sized (file_max_bytes + 1)) none)).block
        let _ ← (S3.exchange s3.bucket creds (.put fullKey (sized file_max_bytes) none)).block
        -- Fetched with room for a larger object, so that a mirror serving one fails the test.
        let fetchLarge (name : String) (h : Segment.Clean name := by decide) := Client.fetch server.port (get name h)
          { maxResponseBytes := 2 * file_max_bytes + Serve.response_headers_max }
        let large ← [fetchLarge "large", fetchLarge "large", fetchLarge "large"].mapM id
        let full ← fetchLarge "full"
        let some emptyKey := S3.Key.of? "empty" | return [("mirror served: `empty` is a key", false)]
        let _ ← (S3.exchange s3.bucket creds (.put emptyKey .empty none)).block
        let empty ← fetch "empty"
        s3.refuse 4
        let refused ← [fetch "b", fetch "b", fetch "b"].mapM id
        let shut ← fetch "b"
        let left ← s3.refusing
        let cached ← fetch "a"
        return [
          ("mirror served: the bucket holds the file", put.isSome),
          ("mirror served: a file is read from the bucket, then from the cache",
            first.status == 200 && first.body == bytes "A" && cache? first == some "miss"
              && again.status == 200 && cache? again == some "hit"),
          ("mirror served: a name no key can be is no file (404)", noKey.status == 404),
          ("mirror served: an object larger than file_max_bytes is 502, three times, and leaves the \
            breaker closed; one of file_max_bytes is served",
            large.all (·.status == 502) && full.status == 200 && full.body.size == file_max_bytes),
          ("mirror served: an empty object, whose every range S3 answers 416, is served empty",
            empty.status == 200 && empty.body.isEmpty),
          ("mirror served: a name the bucket holds no object under is no file (404)",
            noObject.status == 404),
          ("mirror served: three refusals of the bucket are 504, and the fourth request is refused \
            (503) with no call to the bucket",
            refused.all (·.status == 504) && shut.status == 503 && left == 1),
          ("mirror served: while the breaker is open, a file in the cache is still served",
            cached.status == 200 && cache? cached == some "hit") ]
      finally Lanes.block server.stop
  finally
    Lanes.block s3.stop

/-! ## The model check: requests through `Web.router` on instances that each keep their memory -/

private def taskName : Service.AppTask writes → String
  | .request _ => "get file"
  | .worker .. => "worker"
  | .prune .. => "prune"

local instance : Hashable Empty := ⟨fun e => nomatch e⟩
/-- Four requests for `a`, an empty object, on one instance, at most three at a time, with three
calls the bucket does not answer: enough for the breaker to open and refuse the last. -/
def breakerChecked := service [("a", .empty)] (List.replicate 4 (get "a")) 1 { callUnknowns := 3 }

/-- Two requests for `a` and one for `b`, whose bytes are no UTF-8, on two instances, with a
restart: each instance keeps its own cache, and a file is served under its own name, byte for
byte. -/
def instancesChecked :=
  service [("a", bytes "A"), ("b", ⟨#[0xff, 0xfe]⟩)] [get "a", get "a", get "b"] 2 { restarts := 1 }

/-- The breaker opened by one call the bucket leaves unanswered, as `ticks` reads it. -/
def openedByOne : MemConfig := { memConfig with breaker := { memConfig.breaker with failures := 1 } }

/-- Three requests for `a` on one instance, with one call the bucket does not answer and one
restart, while the clock moves past the cache's time and past the breaker's: a file may expire
from the cache, and the breaker may let one call try the bucket. -/
def clockChecked :=
  service [("a", bytes "A")] (List.replicate 3 (get "a")) 1 { callUnknowns := 1, restarts := 1 }
    openedByOne (ticks openedByOne)

/-- The memory of the one instance of `clockChecked` in `s`. -/
def heldBy (s : State) : MemState := clockChecked.memOf s 0

/-- `clockChecked`'s model, run on from `s`: what a run that reached `s` may go on to do. -/
def runOnFrom (s : State) := { Service.model clockChecked with init := [s] }

def expires : String := "a file the cache holds expires, with a request yet to start"

def tries : String :=
  "the breaker, open past its time, lets a request try the bucket, before its call and with a \
    request yet to start"

/-- From `expired`, a state where the cache holds `a` past its time: with no restart since, a
request finds it expired, calls the bucket and is served `a` from it (a `200` the cache did not
serve), and the cache keeps `a` again, until a later time. -/
def refetched (expired : State) : List (Check.Property State) :=
  let old := (heldBy expired).cache.filterMap fun e => if e.key == "a" then some e.until_ms else none
  let fetched (s : State) := ((answeredFor s).filter fun (name, a) =>
    name == some "a" && a.status == 200 && a.cache == some "miss").length
  safety 3 ++
    [ .sometimes "with no restart since, the expired file is fetched from the bucket anew and \
          cached again" fun s =>
        s.faults.restarts == expired.faults.restarts
          && expired.nextCall < s.nextCall && fetched expired < fetched s
          && (heldBy s).cache.any fun e => e.key == "a" && old.all (· < e.until_ms) ]

/-- From `trying`, a state where the breaker tries the bucket and the trying call has not gone:
while it tries, in the same round, at most one call goes, and of the requests answered then at
most one was answered from the bucket, the rest served from the cache or refused; and a request
that misses the cache then is refused. These are counts: which request makes the call is what
`Web.file_calls_when_allowed` and `Web.file_refused_while_open` state, request by request. -/
def oneTry (trying : State) : List (Check.Property State) :=
  let same (s : State) := (heldBy s).breaker == (heldBy trying).breaker
  let refusals (s : State) := ((answered s).filter (·.status == 503)).length
  let fromBucket (s : State) := ((answered s).filter (·.called)).length
  safety 3 ++
    [ .always "while the breaker tries, at most one call goes" fun s =>
        !same s || s.nextCall ≤ trying.nextCall + 1,
      .always "while the breaker tries, at most one request answered is answered from the bucket, \
          the rest served from the cache or refused" fun s =>
        !same s || fromBucket s ≤ fromBucket trying + 1,
      .sometimes "the trying call goes" fun s => same s && s.nextCall == trying.nextCall + 1,
      .sometimes "a request that misses the cache while the breaker tries is refused" fun s =>
        same s && refusals trying < refusals s ]

def clockCheck : IO Testing.Result := do
  let opts : Check.Options State := { states_max := 500_000 }
  let reached := Check.search (Service.model clockChecked)
    (safety 3 ++
      [ .sometimes expires fun s =>
          !s.todo.isEmpty && (heldBy s).cache.any fun e => e.key == "a" && e.until_ms ≤ s.now_ms,
        .sometimes tries fun s =>
          !s.todo.isEmpty && s.nextCall == 1 && match (heldBy s).breaker.phase with
            | .trying until_ms => s.now_ms < until_ms
            | _ => false ])
    opts Service.Label.kind
  let last (p : String) := (reached.witnesses.lookup p).map (·.last)
  -- Each claim is of one run: the state a witness reached, and what a run goes on to from it.
  let reports := match last expires, last tries with
    | some expired, some trying =>
      [reached, Check.search (runOnFrom expired) (refetched expired) opts Service.Label.kind,
        Check.search (runOnFrom trying) (oneTry trying) opts Service.Label.kind]
    | _, _ => [reached]
  let shown := (reports.find? (·.verdict != .complete)).getD reached
  return .check "mirror in the service model, with the clock: every file served is one the \
    bucket was sent, and the calls are no more than the requests not served from the cache nor \
    refused; in one run, a file expires from the cache and is fetched anew, and in another the \
    breaker lets one call try the bucket and refuses a request meanwhile, with a call unanswered \
    and a restart"
    shown (shown.render Service.State.summary (Service.Label.describe taskName))

def clockDst : IO Testing.Result := do
  let report := Check.dstWithRole (Service.model clockChecked) (safety 3) Service.Label.role
    { firstSeed := 1353, runs := 128, maxSteps := 64 }
  return .dst "mirror under clock changes, restarts and unanswered calls" report
    (report.render Service.State.summary (Service.Label.describe taskName))

def breakerCheck : IO Testing.Result := do
  let report := Check.search (Service.model breakerChecked)
    (safety 4 ++
      [ .sometimes "the cache serves a file" fun s => (answered s).any (·.cache == some "hit"),
        .sometimes "the breaker refuses a request" fun s => (answered s).any (·.status == 503) ])
    { constraint := fun s => s.tasks.length ≤ 3, states_max := 1_500_000 } Service.Label.kind
  return .check "mirror in the service model, one instance: every file served is one the bucket \
    was sent, and a file from the cache and a request the breaker refuses make no call, with \
    requests three at a time and three calls unanswered"
    report (report.render Service.State.summary (Service.Label.describe taskName))

def instancesCheck : IO Testing.Result := do
  let report := Check.search (Service.model instancesChecked)
    (safety 3 ++
      [ .sometimes "each of two instances keeps the file in its own cache" fun s =>
          idle s && (List.range 2).all fun k =>
            (instancesChecked.memOf s k).cache.any (·.key == "a"),
        .sometimes "the cache serves a file" fun s => (answered s).any (·.cache == some "hit") ])
    { states_max := 200_000 } Service.Label.kind
  return .check "mirror in the service model, two instances: every file served is one the bucket \
    was sent, and a file from the cache makes no call, with a restart"
    report (report.render Service.State.summary (Service.Label.describe taskName))

end Mirror.Tests

open Lanes.Testing Mirror.Tests in
/-- The proofs built, then the tests, then the model check. -/
def main (args : List String) : IO UInt32 :=
  Lanes.Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms"],
      .tests [pure loopback, pure configured, live],
      .checks [breakerCheck, instancesCheck, clockCheck, clockDst] ]
