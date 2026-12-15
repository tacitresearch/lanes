import Lanes

/-! The shelf's tables, each member's uploads and the sign-in states, and the types they hold:
who a member is (`Member`, and the key it is stored as), an upload's id (`FileId`) and whether
the store holds its file (`UploadState`). -/

namespace Shelf

open Lanes Lanes.Db

/-- A member: the issuer and the subject of an identity a sign-in verified, which do not change.
Two identities are one member only when both their issuers and their subjects are equal. -/
structure Member where
  /-- Who verified the identity: an OpenID issuer, or the provider's API. -/
  issuer : String
  /-- The provider's id for the user, which no other user of the issuer has. -/
  subject : String
  deriving DecidableEq, Hashable, Repr

namespace Member

/-- A character of an issuer or a subject as its key writes it: `\` and `|` behind a `\`, so
that the one `|` the key does not escape is the one between them, and `NUL`, which PostgreSQL
text cannot hold, as `\0`. -/
def escapeChar (c : Char) : List Char :=
  if c = '\\' ∨ c = '|' then ['\\', c] else if c = '\x00' then ['\\', '0'] else [c]

/-- The characters read back from text `escapeChar` wrote, up to the first `|` it did not
escape, and the rest after that `|`. -/
def unescape : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r =>
    if c = '|' then ([], r)
    else if c = '\\' then
      match r with
      | [] => ([], [])
      | d :: r' => let p := unescape r'; ((if d = '0' then '\x00' else d) :: p.1, p.2)
    else let p := unescape r; (c :: p.1, p.2)

theorem unescape_escapeChar (c : Char) (t : List Char) :
    unescape (escapeChar c ++ t) = (c :: (unescape t).1, (unescape t).2) := by
  unfold escapeChar
  by_cases h₁ : c = '\\'
  · subst h₁; simp [unescape]
  by_cases h₂ : c = '|'
  · subst h₂; simp [unescape]
  by_cases h₃ : c = '\x00'
  · subst h₃; simp [unescape]
  · simp only [h₁, h₂, h₃, or_self, ↓reduceIte, List.singleton_append]
    rw [unescape.eq_def]
    simp [h₁, h₂]

theorem unescape_bar (t : List Char) : unescape ('|' :: t) = ([], t) := by
  rw [unescape.eq_def]; simp

theorem unescape_nil : unescape [] = ([], []) := by
  rw [unescape.eq_def]

theorem unescape_escape (l t : List Char) :
    unescape (l.flatMap escapeChar ++ t) = (l ++ (unescape t).1, (unescape t).2) := by
  induction l with
  | nil => simp
  | cons c l ih => simp [List.append_assoc, unescape_escapeChar, ih]

/-- The text a member is stored as: its issuer and its subject, each escaped (`escapeChar`), with
a `|` between them. -/
def key (m : Member) : String :=
  String.ofList (m.issuer.toList.flatMap escapeChar ++ '|' :: m.subject.toList.flatMap escapeChar)

/-- The member `key` wrote `k` for, and none for text it writes for no member. -/
def ofKey? (k : String) : Option Member :=
  let parts := unescape k.toList
  let m : Member := ⟨String.ofList parts.1, String.ofList (unescape parts.2).1⟩
  if m.key = k then some m else none

theorem ofKey?_key (m : Member) : ofKey? m.key = some m := by
  have h := unescape_escape m.issuer.toList ('|' :: m.subject.toList.flatMap escapeChar)
  have hs := unescape_escape m.subject.toList []
  rw [unescape_bar] at h
  rw [unescape_nil, List.append_nil] at hs
  simp only [List.append_nil] at h hs
  have hm : (⟨String.ofList (unescape (key m).toList).1,
      String.ofList (unescape (unescape (key m).toList).2).1⟩ : Member) = m := by
    simp [key, String.toList_ofList, h, hs]
  simp [ofKey?, hm]

theorem key_of_ofKey? {k : String} {m : Member} (h : ofKey? k = some m) : m.key = k := by
  simp only [ofKey?] at h
  split at h
  · cases h; assumption
  · cases h

end Member

/-- A member is stored as its key. -/
instance : Scalar Member := Scalar.ofIso Member.key Member.ofKey? Member.ofKey?_key Member.key_of_ofKey?

/-- A member in a session's cookie is its issuer and its subject; `Web.sessionBox` seals it. -/
instance : ToJson Member := ⟨fun m => toJson (m.issuer, m.subject)⟩
instance : FromJson Member :=
  ⟨fun j => (fromJson? j : Except String (String × String)).map
    fun (issuer, subject) => ⟨issuer, subject⟩⟩
instance : LawfulJson Member := ⟨fun m => by
  show Except.map _ (fromJson? (toJson (m.issuer, m.subject))) = _
  rw [fromJson?_toJson]; rfl⟩
instance : PlainJson Member := ⟨fun m => toJson_plain (m.issuer, m.subject)⟩

/-- An upload's id, drawn by `begin`. The file it names in the store is `Web.objectKey`. -/
structure FileId where
  val : Int64
  deriving DecidableEq, Hashable, Repr, Ord

instance : Scalar FileId :=
  Scalar.ofIso FileId.val (fun i => some ⟨i⟩) (fun _ => rfl) (fun h => by cases h; rfl)

instance : ToJson FileId := ⟨fun f => toJson f.val⟩
instance : FromJson FileId := ⟨fun j => (fromJson? j : Except String Int64).map FileId.mk⟩
instance : LawfulJson FileId := ⟨fun f => by
  show Except.map _ (fromJson? (toJson f.val)) = _
  rw [fromJson?_toJson]; rfl⟩
instance : PlainJson FileId := ⟨fun f => toJson_plain f.val⟩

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

/-- The size an upload's state stores: none while it is pending. -/
def UploadState.bytes? : UploadState → Option Bytes
  | .pending => none
  | .stored b => some b

/-- The state a nullable size is: `NULL` is pending. -/
def UploadState.ofBytes? : Option Bytes → UploadState
  | none => .pending
  | some b => .stored b

/-- An upload's state is one nullable column: `NULL` while pending, the size once stored. -/
instance : ColumnValue UploadState :=
  .ofOption UploadState.bytes? UploadState.ofBytes?
    (by intro s; cases s <;> rfl) (by intro o; cases o <;> rfl)

/-- A session's number, as its cookie and its commands name it. The library's sessions table keys
its rows by the `Int64` itself (`Auth.Rows.SessionRow.id`), drawn by `DbM.freshId`. -/
structure SessionId where
  val : Int64
  deriving DecidableEq, Hashable, Repr

instance : ToJson SessionId := ⟨(toJson ·.val)⟩
instance : FromJson SessionId := ⟨fun j => SessionId.mk <$> fromJson? j⟩
instance : LawfulJson SessionId :=
  ⟨fun a => show SessionId.mk <$> fromJson? (toJson a.val) = .ok a by rw [fromJson?_toJson_int64]; rfl⟩
instance : PlainJson SessionId := ⟨fun a => toJson_plain a.val⟩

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

/-- The work of deleting a removed upload's object (`files/<id>`) from S3, as its job in the
outbox holds it. -/
lanes_data structure DeleteJob where
  file : FileId
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

lanes_data schema ShelfDb where
  uploads
  oauthStates : (Auth.Rows.OAuthStates.tableCodec {})
  sessions : (Auth.Rows.Sessions.tableCodec {})
  deletes : Jobs.Queue DeleteJob

end Shelf
