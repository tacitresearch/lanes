import Lanes

/-! # Rookery's tables (members, posts, follows, rate-limit windows, API keys, failed log-ins and
sessions) and the refined names, post texts and password hashes they hold -/

namespace Rookery

open Lanes Lanes.Db

/-! ## Refined domain types -/

/-- The most characters a name has. -/
def Name.max : Nat := 20

/-- A name: one to `Name.max` lowercase ASCII letters, digits and underscores, so that it is its own
profile's path segment. -/
def Name.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ Name.max && s.toList.all fun c => c.isLower || c.isDigit || c == '_'

/-- A member's name, as every table holds it. -/
abbrev Name := { s : String // Name.valid s }

/-- Why a text is not a name. -/
inductive NameError where
  | empty
  | tooLong
  /-- A character other than a lowercase ASCII letter, a digit or `_`. -/
  | notLowercase
  deriving DecidableEq, Repr

/-- `text` as a name, or why it is not one. -/
def Name.parse (text : String) : Except NameError Name :=
  if h : Name.valid text then .ok ⟨text, h⟩
  else if text.isEmpty then .error .empty
  else if Name.max < text.length then .error .tooLong
  else .error .notLowercase

/-- A name is a path segment as it is: never empty, `.` or `..`, and with no slash. -/
theorem Name.clean (n : Name) : Http.Segment.Clean n.val := by
  obtain ⟨s, h⟩ := n
  simp only [Name.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hpos, -⟩, hall⟩ := h
  refine ⟨?_, ?_, ?_, fun hm => absurd (hall '/' hm) (by decide),
    fun hm => absurd (hall '\\' hm) (by decide)⟩
  · rintro rfl; simp at hpos
  · rintro rfl; exact absurd (hall '.' (by simp)) (by decide)
  · rintro rfl; exact absurd (hall '.' (by simp)) (by decide)

/-- `n`'s profile's path segment. -/
def Name.slug (n : Name) : Http.Slug := ⟨n.val, n.clean⟩

/-- The name a path segment spells, if it is one. -/
def Name.ofSlug? (s : Http.Slug) : Option Name := (Name.parse s.text).toOption

/-- A name's slug spells it. -/
theorem Name.ofSlug?_slug (n : Name) : Name.ofSlug? n.slug = some n := by
  simp [Name.ofSlug?, Name.slug, Name.parse, n.property, Except.toOption]

/-- A slug that spells a name is that name's slug. -/
theorem Name.slug_of_ofSlug? (s : Http.Slug) (n : Name) (h : Name.ofSlug? s = some n) :
    n.slug = s := by
  obtain ⟨text, hc⟩ := s
  simp only [Name.ofSlug?, Name.parse] at h
  split at h
  · simp only [Except.toOption, Option.some.injEq] at h
    subst h; rfl
  · split at h <;> (try split at h) <;> simp [Except.toOption] at h

/-- The most characters a post has. -/
def Body.max : Nat := 280

/-- Whether `cs` has no control character (below U+0020, or U+007F) but a tab or a line break:
`\n`, or the `\r\n` a browser's text box sends. A carriage return on its own is refused. -/
def Body.plain : List Char → Bool
  | [] => true
  | '\r' :: '\n' :: rest => Body.plain rest
  | c :: rest => (c == '\n' || c == '\t' || (0x20 ≤ c.toNat && c.toNat != 0x7f)) && Body.plain rest

/-- A post's text: one to `Body.max` characters, with no control character but a tab or a line
break (`Body.plain`). A NUL byte, which PostgreSQL's text refuses, is one of those. -/
def Body.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ Body.max && Body.plain s.toList

/-- A post's text, as the posts table holds it. -/
abbrev Body := { s : String // Body.valid s }

/-- Why a text is not a post. -/
inductive BodyError where
  | empty
  | tooLong
  | control
  deriving DecidableEq, Repr

/-- `text` as a post, or why it is not one. -/
def Body.parse (text : String) : Except BodyError Body :=
  if h : Body.valid text then .ok ⟨text, h⟩
  else if text.isEmpty then .error .empty
  else if Body.max < text.length then .error .tooLong
  else .error .control

/-- What is stored of a password: an Argon2id PHC string (`Auth.Stored`), so that no command can
store text that no password checks against. -/
abbrev PasswordHash := { s : String // (Auth.Stored.read? s).isSome }

/-- The stored form of a hash the deployment just made. -/
def PasswordHash.ofPhc (p : Auth.Phc) : PasswordHash :=
  ⟨p.encode, by simp [Auth.Stored.read?, Auth.Phc.parse?_encode]⟩

/-- A post's number as a request names it: never negative, as no number the store's sequence
draws is. A stored post's number (`Post.id`) is the `Int64` the transaction drew (`DbM.freshId`),
which the model of the store may draw anywhere in `Int64`, so the row keeps the `Int64` and a
request naming a negative number names no post it could delete. -/
abbrev PostId := { n : Int64 // 0 ≤ n }

/-- The number a bot gives each change it makes through the API, never negative: a change
numbered below the account's last is stale, and one numbered as the last is a retry. -/
abbrev Seq := { n : Int64 // 0 ≤ n }

/-- A session's number, as its cookie and its commands name it. The library's sessions table keys
its rows by the `Int64` itself (`Auth.Rows.SessionRow.id`), drawn anywhere in `Int64`
(`DbM.freshId`), so this wraps the number rather than refining it: no command takes a session for
a time or a token's generation. -/
structure SessionId where
  val : Int64
  deriving DecidableEq, Repr, Hashable

instance : ToJson SessionId := ⟨(toJson ·.val)⟩
instance : FromJson SessionId := ⟨fun j => SessionId.mk <$> fromJson? j⟩
instance : LawfulJson SessionId :=
  ⟨fun a => show SessionId.mk <$> fromJson? (toJson a.val) = .ok a by rw [fromJson?_toJson_int64]; rfl⟩

/-- The generation of a bot's API token: the first is `1`, and each new token the next, which
ends every earlier one. -/
structure Generation where
  val : Int64
  deriving DecidableEq, Repr, Hashable

instance : ToJson Generation := ⟨(toJson ·.val)⟩
instance : FromJson Generation := ⟨fun j => Generation.mk <$> fromJson? j⟩
instance : LawfulJson Generation :=
  ⟨fun a => show Generation.mk <$> fromJson? (toJson a.val) = .ok a by rw [fromJson?_toJson_int64]; rfl⟩
instance : Scalar Generation :=
  .ofIso Generation.val (some ⟨·⟩) (fun _ => rfl) fun h => by cases h; rfl

/-- The first token's generation. -/
def Generation.first : Generation := ⟨1⟩

/-- The generation after `g`. -/
def Generation.next (g : Generation) : Generation := ⟨g.val + 1⟩

/-- Whether an account is a person's or a bot's. Only a bot's account takes an API token. -/
lanes_data inductive Kind where
  | person
  | bot
  deriving DecidableEq, Repr, Hashable, Scalar, TagName, ToJson, FromJson

/-! ## Tables and schema -/

/-- An account. -/
lanes_data structure Member where
  name : Name
  hash : PasswordHash
  kind : Kind
  /-- The generation of the account's current API token, none before its first. -/
  token : Option Generation
  /-- The `seq` of the account's last API change (`keyOf`). -/
  lastSeq : Seq
  deriving DecidableEq, Repr, Hashable
  table members key name

/-- A post, under its author and its number. -/
lanes_data structure Post where
  author : Name
  id : Int64
  body : Body
  posted_s : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table posts key author, id
    index byTime on author, posted_s

/-- `follower` follows `followee`. -/
lanes_data structure Follow where
  follower : Name
  followee : Name
  deriving DecidableEq, Repr, Hashable
  live table follows key follower, followee

/-- An account's rate-limit window: when it started, and the posts counted in it. -/
lanes_data structure Window where
  name : Name
  start_s : Int64
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table windows key name

/-- A visitor's failed log-ins in its window: the visitor (`Visitor.key`), when the window began,
and the failures counted in it. -/
lanes_data structure FailedLogIns where
  visitor : String
  start_s : Int64
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table failures key visitor

/-- The library's sessions table, watched (`live`) so that a session logged out ends the live
streams opened under it (`Router.liveCheckSession`). -/
abbrev sessionsTable : TableCodec Int64 Auth.Rows.SessionRow :=
  let c := Auth.Rows.Sessions.tableCodec {}
  { c with table := { c.table with live := true } }

/-- What an action answers. -/
lanes_data inductive ActReply where
  | posted (post : Int64)
  /-- The account's window holds `Config.maxPerWindow` posts already. -/
  | rateLimited
  | deleted
  /-- The account has no post with that number. -/
  | notYours
  | followed
  /-- The account follows `maxFollowed` accounts already. -/
  | followLimit
  /-- An account follows itself already: its timeline holds its own posts. -/
  | ownAccount
  | unfollowed
  | noSuchAccount
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

/-- Rookery's database. The library's tables key accounts by their names as text. -/
lanes_data schema RookeryDb where
  members
  posts
  follows
  windows
  apiKeys : IdempotencyKeys ActReply
  failures
  sessions : sessionsTable

end Rookery
