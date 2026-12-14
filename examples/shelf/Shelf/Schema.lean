import Lanes

/-! The shelf's tables, each member's uploads and the sign-in states, and the types they hold:
who a member is (`Member`), an upload's id (`FileId`) and whether the store holds its file
(`UploadState`). -/

namespace Shelf

open Lanes Lanes.Db

/-- A member: the issuer and the subject of an identity a sign-in verified, which do not change.
Its only constructor is `Member.of`, so no other text names a member. Its `key` is the issuer's
and the subject's UTF-8, each base64url, joined by a `.`, which base64url never writes: two
identities are one member only when both their issuers and their subjects are equal, and the key
holds no character a cookie or a column could not. -/
structure Member where
  private ofKey ::
  /-- The text the member is stored as. -/
  key : String
  deriving DecidableEq, Hashable, Repr

/-- The member an identity of `issuer` and `subject` is. -/
def Member.of (issuer subject : String) : Member :=
  ⟨Base64.encode .rawUrl issuer.toUTF8 ++ "." ++ Base64.encode .rawUrl subject.toUTF8⟩

/-- A member is stored as its key. A key read back is a member's: only the shelf writes them. -/
instance : Scalar Member :=
  Scalar.ofIso Member.key (fun k => some ⟨k⟩) (fun _ => rfl) (fun h => by cases h; rfl)

/-- A member in a session's cookie is its key; `Web.sessionBox` seals it. -/
instance : ToJson Member := ⟨fun m => toJson m.key⟩
instance : FromJson Member := ⟨fun j => (fromJson? j : Except String String).map Member.ofKey⟩
instance : LawfulJson Member := ⟨fun m => by simp [toJson, fromJson?, Json.getStr?, Except.map]⟩
instance : PlainJson Member := ⟨fun m => toJson_plain m.key⟩

/-- An upload's id, drawn by `begin`. The file it names in the store is `Web.objectKey`. -/
structure FileId where
  val : Int64
  deriving DecidableEq, Hashable, Repr, Ord

instance : Scalar FileId :=
  Scalar.ofIso FileId.val (fun i => some ⟨i⟩) (fun _ => rfl) (fun h => by cases h; rfl)

/-- A file's size in bytes, as the store gives it: a column holds it exactly. -/
abbrev Bytes := Fin (2 ^ 63)

instance : Scalar Bytes := Scalar.ofFin _

/-- Whether the store holds an upload's file. -/
inductive UploadState where
  /-- Begun: the member has the form, and the store has not been seen to hold the file. -/
  | pending
  /-- The store said it holds the file, of this size. -/
  | stored (bytes : Bytes)
  deriving DecidableEq, Hashable, Repr

/-- An upload's state is one nullable column: `NULL` while pending, the size once stored. -/
instance : ColumnValue UploadState where
  ty := Scalar.ty Bytes
  nullable := true
  toValue
    | .pending => .null
    | .stored b => Scalar.toValue b
  ofValue
    | .null => some .pending
    | v => (Scalar.ofValue v).map .stored
  ofValue_toValue
    | .pending => rfl
    | .stored b => by
      have := Scalar.toValue_ne_null b
      split
      · contradiction
      · simp [Scalar.ofValue_toValue]
  toValue_ofValue {v a} h := by
    cases v with
    | null => simp at h; subst h; rfl
    | _ =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact Scalar.toValue_ofValue hb

/-- An upload, keyed by its uploader and its id, so that only a request made as its uploader
names its key. Ids are unique across members (`begin` checks every upload's, by `byId`), since an
id names the upload's file in the store all members share. -/
lanes_data structure Upload where
  owner : Member
  id : FileId
  state : UploadState
  /-- When the upload was begun, in milliseconds since the epoch: a pending upload whose form
  has expired since is pruned. -/
  begun_ms : Int64
  deriving DecidableEq, Repr, Hashable
  table uploads key owner, id
    index byId on id

lanes_data schema ShelfDb where
  uploads
  oauthStates : (Auth.Rows.OAuthStates.tableCodec {})

end Shelf
