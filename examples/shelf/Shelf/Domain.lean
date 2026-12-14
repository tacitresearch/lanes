import Shelf.Schema

/-!
# A shelf of files

Pure `QueryM` / `TxnM` operations on `ShelfDb`. Members sign in via OAuth/OIDC, upload files
directly to S3 via presigned POST forms, verify uploads with an in-route `HEAD` call, and delete
only their own files.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- Why a write is refused, changing nothing. -/
inductive ShelfError where
  /-- The id drawn for an upload is one an upload of some member holds. -/
  | idTaken
  deriving DecidableEq, Repr, Hashable

abbrev ShelfTxn := TxnM ShelfDb ShelfError

/-- What a `begin` answers. -/
inductive Begun where
  /-- The upload's id: the page gives the form that posts its file to the store. -/
  | form (file : Int64)
  /-- The shelf holds as many uploads as it may. -/
  | full
  deriving DecidableEq, Repr, Hashable

/-- What a `seen` answers. -/
inductive Seen where
  | listed
  /-- The store does not hold the file, or the member began no such upload. -/
  | notSeen
  deriving DecidableEq, Repr, Hashable

/-- What a `delete` answers. -/
inductive Deleted where
  | deleted
  /-- The member has no such upload. -/
  | refused
  deriving DecidableEq, Repr, Hashable

structure Config where
  /-- Uploads on the shelf at once, begun or seen, at most `Scan.limit_max`. -/
  maxFiles : Nat := 100

/-- The uploads on the shelf, at most `maxFiles`. -/
def onShelf {E : Type} (config : Config) : QueryM ShelfDb E (List Upload) :=
  ShelfDb.uploadsRef.scanWhere .true_ .pk config.maxFiles

/-- The shelf a member sees: the uploads the store said it holds. -/
def listed (config : Config) : QueryM ShelfDb Empty (List Upload) := do
  return ((← onShelf config).filter (·.size.isSome))

/-- Begin an upload: refused with `full` past `maxFiles`; its id is drawn via `DbM.freshId`, and
a `begin` given an id any upload holds, of whichever member, aborts: the id names the file in the
store (`Settings.objectKey`), which all members share. -/
def begin (config : Config) (who : Member) : ShelfTxn Begun := do
  if config.maxFiles ≤ (← DbM.liftQuery (onShelf config)).length then return .full
  let id ← DbM.freshId
  if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq id) then DbM.abort .idTaken
  if ← ShelfDb.uploadsRef.insert { owner := who, id, size := none } then
    return .form id
  else
    DbM.abort .idTaken

/-- The browser says it posted the file; `size` is what the store answered when asked. A file is
listed only once the store said it holds it, and only under its uploader's key. -/
def seen (who : Member) (file : Int64) (size : Option Nat) : ShelfTxn Seen :=
  match size with
  | some n => do
    if ← ShelfDb.uploadsRef.replace { owner := who, id := file, size := some (Int64.ofNat n) } then
      return .listed
    else return .notSeen
  | none => return .notSeen

/-- Take an upload off the shelf: only its uploader names its key, which starts with the member. -/
def delete (who : Member) (file : Int64) : ShelfTxn Deleted := do
  if ← ShelfDb.uploadsRef.delete (who, file) then return .deleted
  else return .refused

/-- What the shelf writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive ShelfCmd : Type → Type where
  | begin (who : Member) : ShelfCmd Begun
  | seen (who : Member) (file : Int64) (size : Option Nat) : ShelfCmd Seen
  | delete (who : Member) (file : Int64) : ShelfCmd Deleted
  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool
  deriving CmdKind

/-- `cmd` is made as `m`: the member whose uploads alone it may change. The sign-in's claim is
made as no one. -/
def ShelfCmd.MadeAs {R : Type} : ShelfCmd R → Member → Prop
  | .begin who, m | .seen who .., m | .delete who _, m => who = m
  | .claimOAuthState .., _ => False

def cmdHandler (config : Config) : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .begin who => begin config who
    | .seen who file size => seen who file size
    | .delete who file => delete who file
    | .claimOAuthState state expires_ms =>
      Auth.Rows.OAuthStates.claim ShelfDb.oauthStatesRef state expires_ms

/-- Everything the shelf writes with: its commands, and the task that prunes sign-in states. -/
def writes (config : Config) : App.Writes ShelfDb ShelfError ShelfCmd where
  commands := cmdHandler config
  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef]

end Shelf
