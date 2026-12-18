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

/-- What the bucket holds: `a`, and a file as large as the cache keeps and one a byte larger. -/
def files : List (String × ByteArray) :=
  [("a", bytes "A"), ("big", sized cacheable_bytes), ("huge", sized (cacheable_bytes + 1))]

/-- The bucket's answer to each call: none to the calls `down`, and to the others the first answer
the model allows, so the file its name holds, or `missing`. -/
def answering (down : List Nat) (d : BucketState) (c : Rpc.Call MirrorCall) : Option MirrorReply :=
  if c.id ∈ down then none else (bucketAnswers d c.id).head?

/-- The mirror in `Loopback`, the bucket holding `files` and leaving the calls `down` unanswered. -/
def mirror (down : List Nat := []) : Loopback Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp :=
  Loopback.ofUnit router (Mem.held ((bucket files).fake (answering down)))

def cache? (r : Response) : Option String := r.header? "x-mirror-cache"

/-- Each answer of the router in order, the bucket leaving calls 1, 2 and 3 unanswered. -/
def loopback : List (String × Bool) :=
  let lb := mirror [1, 2, 3]
  let (lb, first) := lb.send (get "a")
  let (lb, again) := lb.send (get "a")
  let callsAfterHit := lb.nextCall
  let (lb, lost₁) := lb.send (get "b")
  let (lb, lost₂) := lb.send (get "b")
  let (lb, lost₃) := lb.send (get "b")
  let (lb, refused) := lb.send (get "b")
  let callsWhileOpen := lb.nextCall
  let (lb, cachedWhileOpen) := lb.send (get "a")
  let lb := lb.atTime (lb.now_ms + breakerConfig.open_ms)
  let (lb, tried) := lb.send (get "b")
  let (lb, closed) := lb.send (get "b")
  let (_, fresh) := lb.restart.send (get "a")
  let warm := (mirror.send (get "a")).1
  let expired := (warm.atTime (warm.now_ms + cacheConfig.ttl_ms)).send (get "a")
  let atBound := (mirror.send (get "big")).1.send (get "big")
  let pastBound := (mirror.send (get "huge")).1.send (get "huge")
  [ ("mirror: a file not in the cache is read from the bucket",
      first.status == 200 && first.body == bytes "A" && cache? first == some "miss"),
    ("mirror: a file asked for again is served from the cache, with no call",
      again.status == 200 && again.body == bytes "A" && cache? again == some "hit"
        && callsAfterHit == 1),
    ("mirror: a call the bucket does not answer is 504",
      [lost₁, lost₂, lost₃].all (·.status == 504)),
    ("mirror: after 3 calls in a row unanswered, a request is refused (503) with no call",
      refused.status == 503 && callsWhileOpen == 4),
    ("mirror: while the breaker is open, a file in the cache is still served",
      cachedWhileOpen.status == 200 && cache? cachedWhileOpen == some "hit"),
    ("mirror: once open_ms has passed, one call tries the bucket, and its answer closes the breaker",
      tried.status == 404 && closed.status == 404),
    ("mirror: a restart empties the cache", fresh.status == 200 && cache? fresh == some "miss"),
    ("mirror: a file is read from the bucket again once ttl_ms has passed",
      expired.2.status == 200 && cache? expired.2 == some "miss" && expired.1.nextCall == 2),
    ("mirror: a file of cacheable_bytes is kept in the cache",
      cache? atBound.2 == some "hit" && atBound.1.nextCall == 1),
    ("mirror: a file a byte larger is not", cache? pastBound.2 == some "miss" && pastBound.1.nextCall == 2) ]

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
      let server ← App.start App.Writes.unit router store { port := 0 } (opts := { call := Serve.performCall s3.bucket creds })
      try
        let fetch (name : String) := Client.fetch server.port (get name)
        let first ← fetch "a"
        let again ← fetch "a"
        let noKey ← fetch ""
        let noObject ← fetch "b"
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

local instance : Hashable Empty := ⟨fun e => nomatch e⟩
instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- Four requests for `a` on one instance, at most three at a time, with three calls the bucket does
not answer: enough for the breaker to open and refuse the last. -/
def breakerChecked := service [("a", bytes "A")] (List.replicate 4 (get "a")) 1 { callUnknowns := 3 }

/-- Three requests for `a` on two instances, with a restart: each instance keeps its own cache. -/
def instancesChecked := service [("a", bytes "A")] (List.replicate 3 (get "a")) 2 { restarts := 1 }

def breakerCheck : IO Testing.Result := do
  let report := Check.search (Service.model breakerChecked)
    (safety 4 ++
      [ .sometimes "the cache serves a file" fun s => (answered s).any (·.cache == some "hit"),
        .sometimes "the breaker refuses a request" fun s => (answered s).any (·.status == 503) ])
    { constraint := fun s => s.tasks.length ≤ 3, states_max := 400_000 } Service.Label.kind
  return .check "mirror in the service model, one instance: every file served is one the bucket \
    was sent, and a file from the cache and a request the breaker refuses make no call, with \
    requests three at a time and three calls unanswered"
    report (report.render (fun s => reprStr (answered s)) Service.Label.kind)

def instancesCheck : IO Testing.Result := do
  let report := Check.search (Service.model instancesChecked)
    (safety 3 ++
      [ .sometimes "each of two instances reads the file from the bucket" fun s =>
          idle s && s.nextCall == 3 && (answered s).all (·.cache == some "miss"),
        .sometimes "the cache serves a file" fun s => (answered s).any (·.cache == some "hit") ])
    { states_max := 50_000 } Service.Label.kind
  return .check "mirror in the service model, two instances: every file served is one the bucket \
    was sent, and a file from the cache makes no call, with a restart"
    report (report.render (fun s => reprStr (answered s)) Service.Label.kind)

end Mirror.Tests

open Lanes.Testing Mirror.Tests in
/-- The proofs built, then the tests, then the model check. -/
def main (args : List String) : IO UInt32 :=
  Lanes.Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms"],
      .tests [pure loopback, live],
      .checks [breakerCheck, instancesCheck] ]
