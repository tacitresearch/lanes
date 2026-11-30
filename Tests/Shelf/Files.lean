/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
# A shelf of files

The tables, the transactions, and which requests only read. Members put files on a shared shelf
and take their own off.
This file is logic only: no IO (Lanes rule 2.4), and no theorems. The system is the library's
relay (`Db.Relay.system Request Answer`).
-/

namespace Shelf

open Lanes Lanes.Db

/-- Who signed in, as the bridge names an identity the sign-in verified. -/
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

def schema : Schema := [uploads.table]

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
  /-- Uploads on the shelf at once, begun or seen (rule 2.6), at most `Scan.limit_max`. -/
  maxFiles : Nat := 100

/-- The member a request is made as. -/
def Request.who : Request → Member
  | .list who _ | .begin who _ | .seen who .. | .delete who _ => who

/-- The uploads on the shelf, at most `maxFiles`. -/
def onShelf (config : Config) : Query (List Upload) :=
  uploads.query.scan { table := uploads.table, limit := config.maxFiles }

def list (config : Config) (who : String) (at_s : Nat) : Query Answer := do
  return .shelf who ((← onShelf config).filter (·.size.isSome)) at_s

/-- What each request does. A `begin` past `maxFiles` is refused with `full`; its upload's id is
the call's fresh id, and a `begin` given an id the member's uploads hold aborts. A file is
listed only once the store said it holds it, and only its uploader can have it listed or take
it off: both name the upload by its key, which starts with the member. -/
def handler (config : Config) : Handler Request Answer where
  ids := 1
  txnAt c
    | .list who at_s => (list config who at_s).txn
    | .begin who at_s => do
      if config.maxFiles ≤ (← (onShelf config).txn).length then return .full
      if ← uploads.insert { owner := who, id := c.id 0, size := none } then return .form who (c.id 0) at_s
      else .abort "the upload's id is taken"
    | .seen who file size =>
      match size with
      | some n => do
        if ← uploads.update { owner := who, id := file, size := some (Int64.ofNat n) } then
          return .listed file
        else return .notSeen file
      | none => return .notSeen file
    | .delete who file => do
      if ← uploads.delete [.text who, .int file] then return .deleted file else return .refused file

def queries (config : Config) : Queries (handler config)
  | .list who at_s => some ⟨list config who at_s, fun _ => rfl⟩
  | _ => none

/-- The name a request's calls are counted under on the metrics page. -/
def Request.kind : Request → String
  | .list .. => "list"
  | .begin .. => "begin"
  | .seen .. => "seen"
  | .delete .. => "delete"

def program (config : Config) : Db.Program Request Answer :=
  { schema, handler := handler config, queries := queries config, kind := Request.kind }

end Shelf
