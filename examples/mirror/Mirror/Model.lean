import Lanes.Check
import Lanes.Outside.ObjectStore
import Mirror.Web

/-! The mirror as `Check.Service.ofApp` runs it, on as many instances as asked, each with its own
memory, against its bucket modelled as `Outside.ObjectStore.server`, and the properties its model
check searches. The proofs and the tests import it; `Main` does not. -/

namespace Mirror

open Lanes Lanes.Check Web

/-- What the bucket may hold under each name, and the calls to it still open. -/
abbrev BucketState := Outside.ObjectStore.State String ByteArray

/-- A bucket that holds `files`, as if a put of each had been answered before the mirror
started. -/
def stocked (files : List (String × ByteArray)) : BucketState :=
  { Outside.ObjectStore.server.init with
    settled := files.map fun (name, body) => (name, [some body])
    sent := files }

/-- The bucket as the mirror calls it: `Outside.ObjectStore.server` from `stocked files`, a
`MirrorCall.get` its get of the key's name, answered with an object it may hold no larger than
`file_max_bytes` (the call reads no larger one: `Serve.performCall`), `missing` when it may hold
none, or `refused`, which it may answer to any get. -/
def bucket (files : List (String × ByteArray)) :
    Model.Rpc.Server BucketState MirrorCall MirrorReply Empty where
  init := stocked files
  receive d c := match c.request with
    | .get key => Outside.ObjectStore.server.receive d ⟨c.id, c.deadline_ms, .get key.val⟩
  answer d id
    | .object body =>
      if body.size ≤ file_max_bytes then Outside.ObjectStore.server.answer d id (.found body) else none
    | .missing => Outside.ObjectStore.server.answer d id .missing
    | .refused => Outside.ObjectStore.server.answer d id .refused

/-- The answers `bucket` may give to the open call `id`: each object its name may hold, `refused`
for one larger than `file_max_bytes`, `missing` when it may hold none, and `refused`. -/
def bucketAnswers (d : BucketState) (id : Nat) : List MirrorReply :=
  match d.open_.find? (·.call == id) with
  | some ⟨_, .get name, _⟩ =>
    (d.possible name).map (fun
      | some body => if body.size ≤ file_max_bytes then .object body else .refused
      | none => .missing) ++ [.refused]
  | _ => []

/-- The mirror writes nothing. -/
abbrev writes : App.Writes Unit Empty Db.NoCmd := App.Writes.unit

/-- `bucket` as `Service.ofApp` calls it: a route's call is the bucket's; the mirror has no
workers to call it. -/
def appBucket (files : List (String × ByteArray)) :
    Model.Rpc.Server BucketState (Service.AppCall writes MirrorCall)
      (Service.AppReply writes MirrorReply) Empty where
  init := (bucket files).init
  receive d c := match c.request with
    | .route q => (bucket files).receive d ⟨c.id, c.deadline_ms, q⟩
    | .worker .. => d
  answer d id
    | .route a => (bucket files).answer d id a
    | .worker .. => none

/-- What the model check reads off an answer: its status, its bytes, and whether the cache served
it (`x-mirror-cache`). -/
structure Answered where
  status : Nat
  body : ByteArray
  cache : Option String
  deriving DecidableEq, Hashable

instance : Repr Answered where
  reprPrec a _ := s!"⟨{a.status}, {a.body.size} bytes, {a.cache}⟩"

def Answered.of (r : Http.Response) : Answered :=
  ⟨r.status, r.body, r.headers.lookup "x-mirror-cache"⟩

/-- `GET /f/<name>`. -/
def get (name : String) : Http.Request := { method := .get, path := ["f", name] }

/-- The bytes of `text`. -/
def bytes (text : String) : ByteArray := text.toUTF8

/-- The mirror as `Check.Service.model` runs it: `requests` through `Web.router` on `instances`
instances, each keeping its memory under `cfg`, under `faults`, against a bucket holding `files`,
with the clock moving to each time of `ticks` (none by default: every request arrives at 0). -/
def service (files : List (String × ByteArray)) (requests : List Http.Request)
    (instances : Nat := 1) (faults : Service.Faults := {}) (cfg : MemConfig := memConfig)
    (ticks : List Nat := []) :=
  Service.ofApp writes router () requests Answered.of
    { faults, instances, clock := fun _ _ => ticks } (appBucket files)
    (fun d id => (bucketAnswers d id).map .route) (memory cfg)

/-- The times a model check's clock moves to, for `cfg`: past every entry the cache holds from 0
(`ttl_ms`), and from there past a breaker opened by a call from that time (`get_ms + open_ms`
later), so that a request may find a file expired and the breaker trying the bucket. -/
def ticks (cfg : MemConfig) : List Nat :=
  [cfg.cache.ttl_ms, cfg.cache.ttl_ms + get_ms + cfg.breaker.open_ms]

/-- A state of `service`'s runs. -/
abbrev State := Service.State (Service.AppTask writes) Unit (Service.AppReply writes MirrorReply)
  (Service.AppResult writes Answered) BucketState MemState

/-- The answers given so far. -/
def answered (s : State) : List Answered :=
  s.results.filterMap fun | (_, .response a) => some a | _ => none

/-- The answers given so far, each with the name its request asked for. -/
def answeredFor (s : State) : List (String × Answered) :=
  s.results.filterMap fun
    | (.request req, .response a) => some (req.path.getLast?.getD "", a)
    | _ => none

/-- Whether the request answered `a` called the bucket: all but a file the cache served and a
request the breaker refused. -/
def Answered.called (a : Answered) : Bool := !(a.cache == some "hit" || a.status == 503)

/-- Every task has ended. -/
def idle (s : State) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

/-- What every state of the model check must hold, over `requests` requests: every file served,
from the bucket or the cache, holds bytes a put sent to the bucket under its name; the calls are
never more than the requests not served from the cache nor refused; and once every request is
answered, the calls are as many as the requests answered from the bucket. These count over all
requests: that each request makes one call or none is what `Web.file_cached`,
`Web.file_refused_while_open` and `Web.file_calls_when_allowed` state. -/
def safety (requests : Nat) : List (Check.Property State) :=
  [ .always "every file served holds bytes a put sent to the bucket under its name" fun s =>
      (answeredFor s).all fun (name, a) =>
        a.status != 200 || s.outside.sent.any fun (n, body) =>
          n == name && body == a.body,
    .always "the calls are never more than the requests not served from the cache nor refused"
      fun s => s.nextCall + ((answered s).filter (!·.called)).length ≤ requests,
    .always "once every request is answered, the calls are as many as the requests answered from \
        the bucket" fun s =>
      !(idle s && (answered s).length == requests)
        || s.nextCall == ((answered s).filter (·.called)).length ]

end Mirror
