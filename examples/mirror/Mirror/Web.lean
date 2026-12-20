import Lanes
import Lanes.Services.S3.Basic
import Mirror.Config

/-!
# The mirror on the web

Files served from an S3 bucket at `GET /f/<name>`, through what each instance keeps in its memory
(`Mem`): a cache of the files it served last (`Mem.cache`), so that a file asked for again is
served with no call, and a breaker in front of the bucket (`Mem.breaker`), so that while the
bucket does not answer a request is refused at once rather than held for the call's deadline.

Both are the instance's own and are lost when it restarts: the cache is a copy the bucket holds
the truth of, and the breaker only decides when to ask. They are two stores of one memory
(`memory`): each operation names its store (`MemOp`), and the memory steps that store alone. Its
config (`MemConfig`) is read at start (`Setup.memory`), and the same memory goes to `App.run`,
`Http.Loopback` and `Check.Service.ofApp`.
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

/-- The largest file the cache keeps: with a cache of `capacity` files, it holds at most
`capacity` × 64 KiB of files. -/
def cacheable_bytes : Nat := 64 * 1024

/-- How long a call to the bucket may take. -/
def get_ms : Nat := 5_000

/-- The largest file the mirror serves: the bucket's answer with a larger object is `refused`. -/
def file_max_bytes : Nat := 1024 * 1024

/-- What an instance's memory is asked: its breaker or its cache. -/
inductive MemOp : Type → Type where
  | breaker {β : Type} (op : Mem.Breaker.Op β) : MemOp β
  | cache {β : Type} (op : Mem.Cache.Op String ByteArray β) : MemOp β

/-- What an instance's memory holds: its breaker and its cache. -/
structure MemState where
  breaker : Mem.Breaker.State
  cache : List (Mem.Cache.Entry String ByteArray)
  deriving DecidableEq, Hashable

/-- The memory of each instance under `cfg`: each operation steps its own store and leaves the
other as it was. -/
def memory (cfg : MemConfig) : Mem MemOp MemState where
  init := { breaker := (Mem.breaker cfg.breaker).init, cache := (Mem.cache String ByteArray cfg.cache).init }
  step s
    | .breaker op => let (r, b) := (Mem.breaker cfg.breaker).step s.breaker op; (r, { s with breaker := b })
    | .cache op => let (r, c) := (Mem.cache String ByteArray cfg.cache).step s.cache op; (r, { s with cache := c })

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
    Http.ReadHandlerM.Of Unit Empty MirrorCall MirrorReply MemOp Http.Response := do
  let some key := S3.Key.of? name | return noFile
  if let some body ← Http.HandlerM.mem (.cache (.get now_ms name)) then
    return served body "hit"
  let some ticket ← Http.HandlerM.mem (.breaker (.allow now_ms)) | return shut
  let reply ← Http.HandlerM.call (.get key) get_ms
  let outcome : Mem.Breaker.Outcome := match reply with | .answer _ => .answered | .unknown => .unanswered
  -- The request supplies one clock reading. The breaker uses the deadline conservatively,
  -- while cache freshness starts at arrival so a slow call never extends the TTL.
  Http.HandlerM.mem (.breaker (.report ticket (now_ms + get_ms) outcome))
  match reply with
  | .answer (.object body) =>
    if body.size ≤ cacheable_bytes then Http.HandlerM.mem (.cache (.put now_ms name body))
    return served body "miss"
  | .answer .missing => return noFile
  | .answer .refused => return refused
  | .unknown => return unanswered

/-- The router's type: no table, no abort and no command; calls to the bucket, and the memory. -/
abbrev Router := Http.Router Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp

/-- The mirror's one route. -/
def subRouter : Http.SubRouter Unit Empty Db.NoCmd
    (C := MirrorCall) (A := MirrorReply) (L := MemOp) where
  name := "mirror"
  endpoints := [
    .read "file" Routes.file .anon fun r => file r.captures.text r.arrived_ms ]

/-- The mirror's router. -/
def router : Router := Http.Router.of [subRouter.mount]

end Mirror.Web

namespace Mirror

open Lanes Web

/-- What an instance's memory under `cfg` keeps within: the breaker's count of failures below its
threshold, and the cache at most `capacity` files. -/
def Bounded (cfg : MemConfig) (m : MemState) : Prop :=
  Mem.Breaker.Bounded cfg.breaker m.breaker ∧ m.cache.length ≤ cfg.cache.capacity

/-- **Each step of the mirror's memory keeps it within its bounds**, under every config it reads
at start. -/
theorem memory_preserves (cfg : MemConfig) : (memory cfg).Preserves (Bounded cfg) where
  init := ⟨Mem.Breaker.preserves_bounded.init, Mem.Cache.preserves_bounded.init⟩
  step
    | _, .breaker op, ⟨b, c⟩ => ⟨Mem.Breaker.preserves_bounded.step _ op b, c⟩
    | _, .cache op, ⟨b, c⟩ => ⟨b, Mem.Cache.preserves_bounded.step _ op c⟩

/-- The memory an instance keeps under `cfg`, with the proof of what it keeps within: what `main`
serves and the tests run (`Mem.keep`). -/
def kept (cfg : MemConfig) : Mem.Kept MemOp := Mem.keep (memory cfg) (memory_preserves cfg)

/-- The router, writes and proof-carrying memory supplied to each runner. -/
def application (cfg : MemConfig) : App.Definition Unit Empty Db.NoCmd MirrorCall MirrorReply MemOp :=
  { writes := App.Writes.unit, router := fun _ => Web.router, memory := kept cfg }

end Mirror
