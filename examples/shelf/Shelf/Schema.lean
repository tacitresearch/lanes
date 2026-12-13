import Lanes

/-! The shelf's tables: each member's uploads, and the sign-in states. -/

namespace Shelf

open Lanes Lanes.Db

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
  uploads
  oauthStates : (Auth.Rows.OAuthStates.tableCodec {})

instance : Hashable ShelfDb where
  hash db := mixHash (hash db.uploads) (hash db.oauthStates)

end Shelf
