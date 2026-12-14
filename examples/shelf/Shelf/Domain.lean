import Shelf.Config
import Shelf.Schema

/-!
# A shelf of files

The shelf's queries and transactions on `ShelfDb`, the commands the store runs (`ShelfCmd`,
`cmdHandler`, `writes`), and what each answers. A member begins an upload (`begin`), the store
is asked whether it holds the file (`seen`), and a member takes their own file off (`delete`).
The invariant every command keeps
(`OneOwner`). No IO, no HTTP and no theorems.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- Why a write is refused, changing nothing. -/
inductive ShelfError where
  /-- The id drawn for an upload is one an upload of some member holds: the next try draws
  another. -/
  | idTaken
  deriving DecidableEq, Repr, Hashable

/-- What a member is told of an abort. -/
def ShelfError.message : ShelfError → String
  | .idTaken => "No file was begun; try again."

/-- What a `begin` answers. -/
inductive Begun where
  /-- The upload's id: the page gives the form that posts its file to the store. -/
  | form (file : FileId)
  /-- The shelf holds as many uploads as it may (`Config.maxFiles`). -/
  | full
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
  /-- The store does not hold the file, or the member began no such upload. -/
  | notSeen
  deriving DecidableEq, Repr, Hashable

/-- What a `delete` answers. -/
inductive Deleted where
  /-- The member's upload is off the shelf. -/
  | deleted
  /-- The member has no such upload. -/
  | refused
  deriving DecidableEq, Repr, Hashable

/-- The uploads on the shelf, at most `maxFiles`. -/
def onShelf {E : Type} (config : Config) : QueryM ShelfDb E (List Upload) :=
  ShelfDb.uploadsRef.scanWhere .true_ .pk config.maxFiles

/-- The shelf `who` sees: every member's uploads whose file the store said it holds, and `who`'s
own still pending, which `who` may take off. -/
def listed (config : Config) (who : Member) : QueryM ShelfDb Empty (List Upload) := do
  return (← onShelf config).filter fun u => (u.state matches .stored _) || u.owner == who

/-- Begin an upload, pending until the store holds its file: refused with `full` past `maxFiles`.
Its id is drawn by `DbM.freshId`, and a `begin` that draws an id any upload holds, of whichever
member, aborts: the id names the file in the store (`Web.objectKey`), which all members share. -/
def begin (config : Config) (who : Member) : TxnM ShelfDb ShelfError Begun := do
  if config.maxFiles ≤ (← DbM.liftQuery (onShelf config)).length then return .full
  let id := ⟨← DbM.freshId⟩
  if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq id) then DbM.abort .idTaken
  ShelfDb.uploadsRef.upsert_ { owner := who, id, state := .pending }
  return .form id

/-- The browser says it posted the file, and `head` is what the store answered when asked. The
member's upload is listed only once the store said it holds the file; its owner and its id stay
as they were. -/
def seen (who : Member) (file : FileId) : Head → TxnM ShelfDb ShelfError Seen
  | .stored bytes => do
    if ← ShelfDb.uploadsRef.modify (who, file) ({ · with state := .stored bytes }) then
      return .listed
    else return .notSeen
  | .missing => return .notSeen

/-- Take an upload off the shelf: only its uploader names its key, which starts with the member. -/
def delete (who : Member) (file : FileId) : TxnM ShelfDb ShelfError Deleted := do
  if ← ShelfDb.uploadsRef.delete (who, file) then return .deleted
  else return .refused

/-- What the shelf writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive ShelfCmd : Type → Type where
  | begin (who : Member) : ShelfCmd Begun
  | seen (who : Member) (file : FileId) (head : Head) : ShelfCmd Seen
  | delete (who : Member) (file : FileId) : ShelfCmd Deleted
  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool
  deriving CmdKind

/-- Each command as the transaction the store runs; the sign-in's claim is the library's. -/
def cmdHandler (config : Config) : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .begin who => begin config who
    | .seen who file head => seen who file head
    | .delete who file => delete who file
    | .claimOAuthState state expires_ms =>
      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms

/-- **An id is one member's.** Two uploads of one id are of one member: the id names a file in
the store all members share, so no member's upload names another's file. -/
def OneOwner (db : ShelfDb) : Prop :=
  db.uploads.Every fun u => db.uploads.Every fun u' => u'.id = u.id → u'.owner = u.owner
  deriving Decidable

/-- `OneOwner`, for the checks. -/
def oneOwner : Invariant ShelfDb := { name := "an id is one member's", holds := OneOwner }

/-- Everything the shelf writes with: its commands, and the task that prunes sign-in states. -/
def writes (config : Config) : App.Writes ShelfDb ShelfError ShelfCmd where
  commands := cmdHandler config
  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef]

end Shelf
