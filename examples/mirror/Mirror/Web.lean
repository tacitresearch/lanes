import Lanes
import Lanes.Services.S3.Basic

/-!
# The mirror on the web

Files served from an S3 bucket at `GET /f/<name>`, through what each instance keeps in its memory
(`Mem`): a cache of the files it served last (`Mem.cache`), so that a file asked for again is
served with no call, and a breaker in front of the bucket (`Mem.breaker`), so that while the
bucket does not answer a request is refused at once rather than held for the call's deadline.

Both are the instance's own and are lost when it restarts: the cache is a copy the bucket holds
the truth of, and the breaker only decides when to ask. The application declares them once, as
its `Mem.Of`, and `App.run`, `Http.Loopback` and `Check.Service.ofApp` each run them from there.
-/

namespace Mirror.Web

open Lanes

/-- A call to the bucket: the bytes of the object under `key`. -/
inductive MirrorCall where
  | get (key : S3.Key)
  deriving DecidableEq, Repr, Hashable

/-- The bucket's answer to a `MirrorCall`. -/
inductive MirrorReply where
  | object (body : ByteArray)
  | missing
  /-- It answered with no object the mirror serves: an error of its own (such as `403`, when the
  credentials may not read the object), or an object larger than `file_max_bytes`. -/
  | refused
  deriving DecidableEq, Hashable

/-- When the breaker in front of the bucket opens: after 3 calls in a row the bucket did not
answer, until 10 s after the last one's deadline. -/
def breakerConfig : Mem.Breaker.Config := { failures := 3, open_ms := 10_000 }

/-- The cache: at most 64 files, the newest put, each for at most 30 s after it was read. -/
def cacheConfig : Mem.Cache.Config := { capacity := 64, ttl_ms := 30_000 }

/-- The largest file the cache keeps: with `cacheConfig.capacity`, the cache holds at most 4 MiB
of files. -/
def cacheable_bytes : Nat := 64 * 1024

/-- How long a call to the bucket may take. -/
def get_ms : Nat := 5_000

/-- The largest file the mirror serves: the bucket's answer with a larger object is `refused`. -/
def file_max_bytes : Nat := 1024 * 1024

/-- What an instance's memory is asked: its breaker (`left`) or its cache (`right`). -/
abbrev MemOp := Mem.Both Mem.Breaker.Op (Mem.Cache.Op String ByteArray)

/-- What an instance's memory holds: its breaker and its cache. -/
abbrev MemState := Mem.Breaker.State × List (Mem.Cache.Entry String ByteArray)

/-- The memory of each instance: the breaker and the cache side by side. -/
def memory : Mem MemOp MemState :=
  Mem.both (Mem.breaker breakerConfig) (Mem.cache String ByteArray cacheConfig)

instance : Mem.Of MemOp MemState := ⟨memory⟩

namespace Routes

/-- `GET /f/<name>`: the file. -/
def file : Http.Route Http.Slug := .get ("f" /> .slug)

end Routes

/-- The answer with a file's bytes, saying whether the cache served it (`x-mirror-cache`). -/
def served (body : ByteArray) (cache : String) : Http.Response :=
  { status := 200, body
    headers := [("content-type", "application/octet-stream"), ("x-mirror-cache", cache)] }

/-- The answer while the breaker is shut: the bucket is not asked. -/
def shut : Http.Response := Http.Response.text "The bucket is not answering: try again soon." 503

/-- The answer when the bucket holds no object under the name. -/
def noFile : Http.Response := Http.Response.text "No such file." 404

/-- The answer when the bucket gave no answer in time. -/
def unanswered : Http.Response := Http.Response.text "The bucket did not answer." 504

/-- The answer when the bucket answered with no file the mirror serves. -/
def refused : Http.Response := Http.Response.text "The bucket did not give the file." 502

/-- The file `name`, at `now_ms`: no file when `name` is no key of the bucket; else from the cache
when it holds it; else from the bucket, when the breaker lets a call go, keeping it in the cache
when it is small enough. The breaker is told, with the ticket it gave, whether the bucket
answered. A route reads no clock after its call, so it tells the breaker the call ended at its
deadline, `get_ms` after the request arrived: the breaker stays open `open_ms` after that. -/
def file (name : String) (now_ms : Nat) :
    Http.HandlerM.Of Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp Http.Response := do
  let some key := S3.Key.of? name | return noFile
  if let some body ← Http.HandlerM.mem (.right (.get now_ms name)) then
    return served body "hit"
  let some ticket ← Http.HandlerM.mem (.left (.allow now_ms)) | return shut
  let reply ← Http.HandlerM.call (.get key) get_ms
  let outcome : Mem.Breaker.Outcome := match reply with | .answer _ => .answered | .unknown => .unanswered
  Http.HandlerM.mem (.left (.report ticket (now_ms + get_ms) outcome))
  match reply with
  | .answer (.object body) =>
    if body.size ≤ cacheable_bytes then Http.HandlerM.mem (.right (.put now_ms name body))
    return served body "miss"
  | .answer .missing => return noFile
  | .answer .refused => return refused
  | .unknown => return unanswered

/-- The router's type: no table, no abort and no command; calls to the bucket, and the memory. -/
abbrev Router := Http.Router Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp

/-- The mirror's one route. -/
def subRouter : Http.SubRouter Unit Empty Db.NoCmd Unit Unit MirrorCall MirrorReply Unit MemOp where
  name := "mirror"
  endpoints := [
    .read "file" Routes.file .anon fun r => file r.captures.text r.arrived_ms ]

/-- The mirror's router. -/
def router : Router := Http.Router.of [subRouter.mount]

end Mirror.Web
