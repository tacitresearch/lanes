import Shelf.Config
import Shelf.Schema

/-!
# A shelf of files

Who is a member (`admits`), the shelf's queries and transactions on `ShelfDb`, the commands the
store runs (`ShelfCmd`, `cmdHandler`, `writes`), and what each answers. A member begins an upload
(`begin`), the store is asked whether it holds the file (`seen`), and a member takes their own
file off (`delete`). The invariant every write keeps (`ShelfInv`). No IO, no HTTP and no
theorems.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- Whether `email` is an address at `domain`, letters in any case. -/
def atDomain (email domain : String) : Bool :=
  match email.toLower.splitOn "@" with
  | [_, host] => host == domain
  | _ => false

/-- Whether the entry `a` admits `who`, whose provider verified the address `email`, letters in
any case. An address entry admits that address. A domain entry admits an address at the domain
only from an account the provider says the domain administers (`hostedDomain`, Google's `hd`): a
verified address alone does not show that the domain's owner still lets its holder in, since a
personal account keeps it after they leave. So a provider that attests no domain, such as GitHub,
is admitted by address entries only. -/
def Admit.admits (a : Admit) (who : OAuth.Identity) (email : String) : Bool :=
  match a with
  | .address listed => email.toLower == listed
  | .domain listed => atDomain email listed && who.hostedDomain.map (·.toLower) == some listed

/-- Whether `who` is a member of the shelf: its provider verified its email address, and an entry
of `members` admits it (`Admit.admits`). With no entry, no one is. -/
def admits (members : List Admit) (who : OAuth.Identity) : Bool :=
  who.emailVerified && match who.email with
    | some email => members.any (·.admits who email)
    | none => false

/-- Why a write is refused, changing nothing. -/
inductive ShelfError where
  /-- The id drawn for an upload is one an upload of some member holds: the next try draws
  another. -/
  | idTaken
  /-- A delete job's row leaves no headroom in its outbox queue. -/
  | jobTooLarge
  deriving DecidableEq, Repr, Hashable

/-- Why the delete job of an upload was not enqueued. -/
def deleteJobError : Jobs.Queue.EnqueueError → ShelfError
  | .idTaken => .idTaken
  | .noHeadroom => .jobTooLarge

/-- The object key an upload's file has in the store (`files/<id>`), also used as the
idempotency key of its delete job in `ShelfDb.deletesQueue`. -/
def deleteKey (file : FileId) : String := (S3.Key.numbered "files/" file.val.toUInt64).val

/-- What a `begin` answers. -/
inductive Begun where
  /-- The upload's id: the page gives the form that posts its file to the store. -/
  | form (file : FileId)
  /-- The shelf holds as many uploads as it may (`Config.maxFiles`). -/
  | full
  /-- The member holds as many pending uploads as they may (`Config.pendingMax`). -/
  | tooManyPending
  deriving DecidableEq, Repr, Hashable

/-- What the store said when asked whether it holds a file. -/
inductive Head where
  /-- It holds the file, of this size. -/
  | stored (bytes : Bytes)
  /-- It does not hold the file. -/
  | missing
  deriving DecidableEq, Repr, Hashable

/-- What a `seen` answers. -/
inductive Seen where
  /-- The upload is on the shelf for every member to see. -/
  | listed
  /-- The store does not hold the file, the member began no such upload, or it is already stored. -/
  | notSeen
  deriving DecidableEq, Repr, Hashable

/-- What a `delete` answers. -/
inductive Deleted where
  /-- The member's upload is off the shelf. -/
  | deleted
  /-- The member has no such upload. -/
  | refused
  deriving DecidableEq, Repr, Hashable

/-- The uploads on the shelf, at most one scan's worth (`Sql.Scan.limit_max`), which is at least
any `maxFiles` (`MaxFiles`): lowering `maxFiles` hides none. -/
def onShelf {E : Type} : QueryM ShelfDb E (List Upload) :=
  ShelfDb.uploadsRef.scanWhere .true_ .pk Sql.Scan.limit_max

/-- How many uploads are on the shelf, begun or stored. -/
def count : QueryM ShelfDb Empty Nat :=
  ShelfDb.uploadsRef.countWhere .true_

/-- `state IS NULL`: the uploads still pending. -/
def pending : WhereClause uploads := uploads.col.state.isNullBy UploadState.bytes?

/-- `owner = who AND state IS NULL`: `who`'s uploads still pending. -/
def pendingOf (who : Member) : WhereClause uploads :=
  (uploads.col.owner.eq who).and pending

/-- How many pending uploads `who` holds. -/
def pendingCount (who : Member) : QueryM ShelfDb Empty Nat :=
  ShelfDb.uploadsRef.countWhere (pendingOf who)

/-- The shelf `who` sees: every member's uploads whose file the store said it holds, and `who`'s
own still pending, which `who` may take off. -/
def listed (who : Member) : QueryM ShelfDb Empty (List Upload) := do
  return (← onShelf).filter fun u => (u.state matches .stored _) || u.owner == who

/-- Begin an upload, pending until the store holds its file: refused with `full` past `maxFiles`,
or `tooManyPending` when `who` already holds `pendingMax` pending uploads. Its id is drawn by
`DbM.freshId`, and a `begin` that draws an id any upload holds, of whichever member, aborts: the
id names the file in the store (`Web.objectKey`), which all members share. -/
def begin (maxFiles pendingMax : MaxFiles) (who : Member) : TxnM ShelfDb ShelfError Begun := do
  if maxFiles ≤ (← count) then return .full
  if pendingMax ≤ (← pendingCount who) then return .tooManyPending
  let id := ⟨← DbM.freshId⟩
  if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq id) then DbM.abort .idTaken
  ShelfDb.uploadsRef.upsert_ { owner := who, id, state := .pending, begun_ms := ← DbM.nowMs }
  return .form id

/-- The browser says it posted the file, and `head` is what the store answered when asked. The
member's pending upload is listed only once the store said it holds the file; an upload already
stored is refused without mutating, and its owner and its id stay as they were. -/
def seen (who : Member) (file : FileId) : Head → TxnM ShelfDb ShelfError Seen
  | .stored bytes => do
    match ← ShelfDb.uploadsRef.get (who, file) with
    | some u =>
      match u.state with
      | .pending =>
        if u.owner == who && u.id == file then
          ShelfDb.uploadsRef.upsert_ { u with state := .stored bytes }
          return .listed
        else return .notSeen
      | .stored _ => return .notSeen
    | none => return .notSeen
  | .missing => return .notSeen

/-- How long a pending upload is kept after it was begun: its form's life and the grace after
it, in milliseconds. -/
def pendingRetention_ms (config : Config) : Nat :=
  (config.upload_s.val + config.prune_grace_s.val) * 1000

/-- When the S3 `DELETE` job for an upload begun at `begun_ms` is due: at least `now_ms`, and not
before the upload form's expiry plus `prune_grace_s` (`pendingRetention_ms`), so a late client S3
`POST` under an unexpired upload form cannot land after an immediate `DELETE` and leave orphaned
bytes. -/
def deleteDueMs (config : Config) (begun_ms now_ms : Int64) : Int64 :=
  let afterForm := begun_ms + Int64.ofNat (pendingRetention_ms config)
  if afterForm < now_ms then now_ms else afterForm

/-- Take an upload off the shelf and enqueue an S3 `DELETE` job for its object key (`deleteKey`)
in the same transaction, due at `deleteDueMs` (after form expiry + grace, or immediately once that
window has elapsed): only its uploader names its key, which starts with the member. -/
def delete (config : Config) (who : Member) (file : FileId) : TxnM ShelfDb ShelfError Deleted := do
  match ← ShelfDb.uploadsRef.deleteReturning (who, file) with
  | some u =>
    let now_ms ← DbM.nowMs
    let _ ← ShelfDb.deletesQueue.enqueueWithId
      { id := file.val, key := deleteKey file, work := { file }
        due_ms := deleteDueMs config u.begun_ms now_ms, created_at_ms := now_ms }
      deleteJobError
    return .deleted
  | none => return .refused

/-- Take off the shelf every upload still pending that was begun before `cutoff_ms`: its form
has expired, so its file never reaches the store. -/
def prunePending (cutoff_ms : Int64) : TxnM ShelfDb ShelfError Nat :=
  ShelfDb.uploadsRef.deleteWhereCount (pending.and (uploads.col.begun_ms.lt cutoff_ms))

/-- Open a revocable session for `who` at `at_s` under a fresh id (`Auth.Rows.Sessions.createFresh`),
aborting `idTaken` if the drawn id is already held. -/
def openSession (who : Member) (at_s : Int64) : TxnM ShelfDb ShelfError SessionId := do
  let some id ← Auth.Rows.Sessions.createFresh ShelfDb.sessionsRef who.key at_s
    | DbM.abort .idTaken
  return ⟨id⟩

/-- Revoke a session by deleting its row: any cookie carrying `sid` is rejected immediately. -/
def closeSession (sid : SessionId) : TxnM ShelfDb ShelfError Unit :=
  Auth.Rows.Sessions.close ShelfDb.sessionsRef sid.val

/-- The `started_s` column of `ShelfDb.sessions`, for pruning expired session rows. -/
def sessionStarted : Column ShelfDb.sessionsCodec Int64 :=
  Column.of ShelfDb.sessionsCodec 2 "started_s" (·.started_s)
    (fun s t => { s with started_s := t }) (fun _ => rfl) (fun _ _ => rfl) (by decide)

/-- Take off every session begun before `cutoff_ms / 1000`: past `Config.session_s`, it has
expired and lets no one in. -/
def pruneSessions (cutoff_ms : Int64) : TxnM ShelfDb ShelfError Nat :=
  ShelfDb.sessionsRef.deleteWhereCount (sessionStarted.lt (cutoff_ms / 1000))

/-- What S3's answer to `DELETE` means for the outbox job: `200`/`204` (`.deleted`) or `404`
(`.missing` or `.refused 404 _`) means the object is gone (`.ok`), while any other refusal is
retried. -/
def classifyDelete : S3.Answer → Jobs.Verdict
  | .deleted | .missing => .ok
  | .refused status code =>
    if status == 404 then .ok
    else .retry s!"s3 {status} {code}"
  | _ => .retry "s3 unexpected answer"

/-- The delete worker's lease: the outbox's tuning, how long an attempt waits, and
`classifyDelete`. -/
def Config.deleteLease (config : Config) : Lease.Config S3.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms
    attempt_lt_lease := config.attempt_lt_lease, classify := classifyDelete }

/-- The pure half of the S3 object-delete worker. `Serve.workers` pairs it with how it sends
S3 `DELETE`, and `App.Config` checks that pairing against `writes` by `rfl`. -/
def deleteWorker (config : Config) : App.Worker ShelfDb ShelfError where
  W := DeleteJob
  A := S3.Answer
  queue := ShelfDb.deletesQueue
  lease := config.deleteLease
  poll_ms := config.poll_ms

/-- What the shelf writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive ShelfCmd : Type → Type where
  | begin (who : Member) : ShelfCmd Begun
  | seen (who : Member) (file : FileId) (head : Head) : ShelfCmd Seen
  | delete (who : Member) (file : FileId) : ShelfCmd Deleted
  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool
  | openSession (who : Member) (at_s : Int64) : ShelfCmd SessionId
  | closeSession (sid : SessionId) : ShelfCmd Unit
  deriving CmdKind

/-- Each command as the transaction the store runs; the sign-in's claim and session writes use
the library's `Auth.Rows`. -/
def cmdHandler (config : Config) : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .begin who => begin config.maxFiles config.pendingMax who
    | .seen who file head => seen who file head
    | .delete who file => delete config who file
    | .claimOAuthState state expires_ms =>
      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms
    | .openSession who at_s => openSession who at_s
    | .closeSession sid => closeSession sid

/-- **An id is one member's.** Two uploads of one id are of one member: the id names a file in
the store all members share, so no member's upload names another's file. -/
def OneOwner (db : ShelfDb) : Prop :=
  db.uploads.Every fun u => db.uploads.Every fun u' => u'.id = u.id → u'.owner = u.owner
  deriving Decidable

/-- **The shelf holds at most `maxFiles` uploads**, begun or stored. -/
def Bounded (config : Config) (db : ShelfDb) : Prop := db.uploads.size ≤ config.maxFiles.val
  deriving Decidable

/-- **Each member holds at most `pendingMax` pending uploads.** -/
def PendingBounded (config : Config) (db : ShelfDb) : Prop :=
  db.uploads.Every fun u => db.uploads.countWhere (pendingOf u.owner).eval ≤ config.pendingMax.val
  deriving Decidable

/-- What every write of the shelf keeps: an id is one member's, the shelf holds at most
`maxFiles` uploads, and each member holds at most `pendingMax` pending uploads. -/
def ShelfInv (config : Config) (db : ShelfDb) : Prop :=
  OneOwner db ∧ Bounded config db ∧ PendingBounded config db
  deriving Decidable

/-- `ShelfInv`, for the checks. -/
def shelfInv (config : Config) : Invariant ShelfDb :=
  { name := "an id is one member's, the shelf holds at most maxFiles uploads, and each member holds at most pendingMax pending uploads"
    holds := ShelfInv config }

/-- Everything the shelf writes with: its commands, its S3 object-delete worker, and the tasks
that prune sign-in states, pending uploads kept `pendingRetention_ms`, and expired sessions. -/
def writes (config : Config) : App.Writes ShelfDb ShelfError ShelfCmd where
  commands := cmdHandler config
  workers := [deleteWorker config]
  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef,
    { name := "prune.uploads", retention_ms := pendingRetention_ms config, run := prunePending },
    { name := "prune.sessions", retention_ms := config.session_s.val * 1000, run := pruneSessions }]

end Shelf
