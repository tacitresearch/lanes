/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
# A shelf of files

Typed schema (`lanes_data schema ShelfDb`), `TableMap`, and pure `QueryM` / `TxnM` operations.
Members put files on a shared shelf and take their own off.
This file is logic only: no IO, and no theorems.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM

/-- Who signed in, as the router names an identity the sign-in verified. -/
abbrev Member := String

/-- An upload, keyed by its uploader and its id, so that only a request made as its uploader
names its key. -/
lanes_data structure Upload where
  owner : String
  id : Int64
  /-- The size the store gave when it was asked; `none` until it held the file. -/
  size : Option Int64
  deriving DecidableEq, Repr, Hashable
  table uploads key owner, id

lanes_data schema ShelfDb where
  uploads : Rows uploads
  oauthStates : Rows (Auth.Rows.OAuthStates.tableCodec {})

instance : Hashable ShelfDb where
  hash db := mixHash (hash db.uploads) (hash db.oauthStates)

abbrev ShelfQuery := QueryM ShelfDb String
abbrev ShelfTxn := TxnM ShelfDb String

inductive Request where
  | list (who : String) (at_s : Nat)
  /-- Begin an upload: the answer is a form to post the file to the store. -/
  | begin (who : String) (at_s : Nat)
  /-- The browser says it posted the file; `size` is what the store answered when asked. -/
  | seen (who : String) (file : Int64) (size : Option Nat)
  | delete (who : String) (file : Int64)
  deriving DecidableEq, Repr, Hashable

inductive Answer where
  | shelf (viewer : String) (files : List Upload) (at_s : Nat)
  | form (viewer : String) (file : Int64) (at_s : Nat)
  | listed (file : Int64)
  | notSeen (file : Int64)
  | deleted (file : Int64)
  | refused (file : Int64)
  | full
  deriving DecidableEq, Repr, Hashable

structure Config where
  /-- Uploads on the shelf at once, begun or seen, at most `Scan.limit_max`. -/
  maxFiles : Nat := 100

/-- The member a request is made as. -/
def Request.who : Request → Member
  | .list who _ | .begin who _ | .seen who .. | .delete who _ => who

/-- The uploads on the shelf, at most `maxFiles`. -/
def onShelf (config : Config) : ShelfQuery (List Upload) :=
  ShelfDb.uploadsRef.scanWhere .true_ .pk config.maxFiles

def list (config : Config) (who : String) (at_s : Nat) : ShelfQuery Answer := do
  return .shelf who ((← onShelf config).filter (·.size.isSome)) at_s

/-- What each request does. A `begin` past `maxFiles` is refused with `full`; its upload's id is
allocated via `DbM.freshId`, and a `begin` given an id the member's uploads hold aborts. A file is
listed only once the store said it holds it, and only its uploader can have it listed or take it
off: both name the upload by its key, which starts with the member. -/
def exec (config : Config) : Request → ShelfTxn Answer
  | .list who at_s => DbM.liftQuery (list config who at_s)
  | .begin who at_s => do
    if config.maxFiles ≤ (← DbM.liftQuery (onShelf config)).length then return .full
    let id ← DbM.freshId
    if ← ShelfDb.uploadsRef.insert { owner := who, id, size := none } then
      return .form who id at_s
    else
      DbM.abort "the upload's id is taken"
  | .seen who file size =>
    match size with
    | some n => do
      if ← ShelfDb.uploadsRef.replace { owner := who, id := file, size := some (Int64.ofNat n) } then
        return .listed file
      else return .notSeen file
    | none => return .notSeen file
  | .delete who file => do
    if ← ShelfDb.uploadsRef.delete (who, file) then return .deleted file
    else return .refused file

lanes_data inductive ShelfCmd : Type → Type where
  | act (r : Request) : ShelfCmd Answer
  | claimOAuthState (state : String) (expires_ms : Int64) : ShelfCmd Bool
  deriving CmdKind

def cmdHandler (config : Config) : CmdHandler ShelfDb String ShelfCmd where
  run
    | .act r => exec config r
    | .claimOAuthState state expires_ms =>
      Auth.Rows.OAuthStates.claimM ShelfDb.oauthStatesRef state expires_ms

def spec (config : Config) : App.Spec ShelfDb String ShelfCmd where
  handler := cmdHandler config
  prunes := [Auth.Rows.OAuthStates.pruneTask ShelfDb.oauthStatesRef]

end Shelf
