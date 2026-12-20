import Lanes.Check
import Lanes.Outside.ObjectStore
import Shelf.Web

/-! The shelf as `Check.Service.model` runs it, composed with `Outside.ObjectStore.server`, and the
properties its model check searches. The proofs and the tests both import it; `Main` does not. -/

namespace Shelf

open Lanes Lanes.Db Lanes.Check Web

/-- What the shelf's service model sends to the outside: an object-store request (`head`, a
browser's `granted` put, or an outside `put`/`delete`/`get`), or `none` for a sign-in call that the
object store ignores. -/
abbrev StoreCall := Option (Outside.ObjectStore.Request S3.Key Bytes)

/-- What the object store answers in the shelf's service model: a `head` answer (`Head`), or an
answer to a non-`head` object-store request (`stored`, `deleted`, `refused`). -/
inductive StoreAnswer where
  | head (head : Head)
  | stored
  | deleted
  | refused
  deriving DecidableEq, Repr, Hashable

/-- Each `StoreAnswer` as `Outside.ObjectStore.Answer Bytes`. -/
def StoreAnswer.modelled : StoreAnswer → Model.Rpc.Reply (Outside.ObjectStore.Answer Bytes)
  | .head (.stored _) => .answer .present
  | .head .missing => .answer .missing
  | .stored => .answer .stored
  | .deleted => .answer .deleted
  | .refused => .answer .refused

/-- The object store's state: open calls, settled outcomes, puts sent, objects read, and keys a
`head` answered `present`. -/
abbrev StoreState := Outside.ObjectStore.State S3.Key Bytes

/-- The outside server: `Outside.ObjectStore.server` for object-store requests (`some req`),
ignoring sign-in calls (`none`). -/
def objectStore : Model.Rpc.Server StoreState StoreCall StoreAnswer Empty where
  init := Outside.ObjectStore.server.init
  receive d call :=
    match call.request with
    | some req => Outside.ObjectStore.server.receive d ⟨call.id, call.deadline_ms, req⟩
    | none => d
  answer d call a :=
    (Outside.ObjectStore.server.read StoreAnswer.modelled).answer d call a

/-- The router's commands as the store runs them. Its `head` calls reach `objectStore` under
`Web.objectKey`; sign-in calls (`oauth`) are ignored by the object store. -/
def routes (config : Config) :
    Service.Routes ShelfDb ShelfError ShelfCmd StoreCall StoreAnswer ShelfCall ShelfReply where
  cmd c := (cmdHandler config).run c
  liftCall
    | .head file => some (.head (objectKey file))
    | .oauth _ => none
  projectReply
    | .answer (.head head) => .answer (.head head)
    | .answer .stored | .answer .deleted | .answer .refused | .unknown => .unknown

/-- A request as a task: what `Web.router` decides for it, answered as `observe` reads the
response. -/
def route {R : Type} (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (observe : Http.Response → R) (request : Http.Request) :
    Workflow ShelfDb ShelfError StoreCall StoreAnswer R :=
  (routes config).decide (router config s signIn) observe request

/-- What the model runs: an HTTP request, a prune of the pending uploads begun before `cutoff_ms`
as `writes`' prune task runs it, a prune of expired sessions, opening a session (`openSession`),
a browser's upload through the signed form (`granted`, never answered to the shelf), or an outside
write (`put` or `delete`) to the bucket. -/
inductive Task where
  | request (request : Http.Request)
  | prune (cutoff_ms : Int64)
  | pruneSessions (cutoff_ms : Int64)
  | signIn (who : Member) (at_s : Int64)
  | upload (file : FileId) (bytes : Bytes)
  | put (file : FileId) (bytes : Bytes)
  | deleteObject (file : FileId)
  deriving DecidableEq, Hashable, Repr

/-- How many uploads a prune took off: `0` when it did not commit. -/
def pruned : Db.Outcome ShelfError Nat → Nat
  | .ok n => n
  | _ => 0

/-- Interpret a task once. Only the final observation differs between the status search
and the redirect search. A cutoff here is an arbitrary stress input. Scheduled cleanup
uses `PruneTask.cutoff?` on the registered task. -/
def Task.run {R : Type} (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (response : Http.Response → R) (result : Nat → R) :
    Task → Workflow ShelfDb ShelfError StoreCall StoreAnswer R
  | .request r => route config s signIn response r
  | .prune cutoff_ms => .txn (prunePending cutoff_ms) fun o => .done (result (pruned o))
  | .pruneSessions cutoff_ms =>
    .txn (config.sessionTable.pruneTask.run cutoff_ms) fun o => .done (result (pruned o))
  | .signIn who at_s => .txn (openSession who at_s) fun o =>
    .done (result (match o with | .ok _ => 0 | _ => 503))
  | .upload file bytes => .call (some (.granted (objectKey file) bytes)) 0 fun _ => .done (result 0)
  | .put file bytes => .call (some (.put (objectKey file) bytes)) 0 fun _ => .done (result 0)
  | .deleteObject file => .call (some (.delete (objectKey file))) 0 fun _ => .done (result 0)

/-- The shelf as `Check.Service.model` runs it: each of `tasks` from `db` (defaulting to the
empty database), composed with `objectStore` (`Outside.ObjectStore.server`), under `faults`. -/
def service (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (tasks : List Task) (answers : List StoreAnswer) (faults : Service.Faults := {})
    (db : ShelfDb := ShelfDb.empty) :
    Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer Nat StoreState Empty where
  task := Task.run config s signIn (·.status) id
  db := db
  todo := tasks
  outside := objectStore
  answers _ _ := answers
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Task ShelfDb StoreAnswer Nat StoreState

/-- Every upload recorded with a size was answered `present` by a `head`, so a `put` (or `granted`
upload) was sent under its key. -/
def storedHeldSent (s : State) : Bool :=
  s.db.uploads.rows.all fun u =>
    match u.state with
    | .pending => true
    | .stored _ =>
      s.outside.held.contains (objectKey u.id) && s.outside.sent.any (·.1 == objectKey u.id)

/-- What the model check searches for: `shelfInv` and `storedHeldSent` in every state, and states
where a file is listed, a write is refused, the store's answer is not known and a pending upload is
pruned, so that the search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (shelfInv config).always (·.db),
    .always "every listed upload was answered present by a head, so a put was sent under its key"
      storedHeldSent,
    .sometimes "a file is listed" fun s => s.db.uploads.rows.any (·.state matches .stored _),
    .sometimes "a write is refused" fun s => s.results.any (·.2 == 403),
    .sometimes "whether the store holds a file is not known" fun s => s.results.any (·.2 == 504),
    .sometimes "a pending upload is pruned" fun s =>
      s.results.any fun (t, n) => (t matches .prune _) && 0 < n ]

end Shelf
