import Lanes.Check
import Lanes.Testing
import Shelf.Model
import Shelf.Serve

/-!
The shelf the tests run: its settings, two members and their signed-in requests, and the model
check of requests through `Web.router` composed with `Outside.ObjectStore.server`, with seeded
bugs it must catch. `Proofs/Checked.lean` imports it, so the theorems are of these runs.
-/

namespace Shelf.Tests

open Lanes Lanes.Db Lanes.Http Lanes.Check Lanes.Testing Shelf.Web

/-! ## A shelf to test -/

/-- The origin the tests' shelf is configured with and their requests come from. -/
def testOrigin : String := "http://shelf.test"

/-- The tests' limits: one upload at once, of at most a kilobyte, and every verified address at
`example.com` of an account that domain administers a member, as the fake provider's
`googleUser`s are. -/
def config : Config :=
  { maxFiles := ⟨1, by decide⟩, length := ⟨1, 1024, by decide, by decide⟩
    members := [.domain "example.com"] }

/-- What the tests' shelf is set up with, as `main` reads a `Setup`: no provider, since the tests
sign in by cookie or with the test kit's fake provider. -/
def testSetup : Setup :=
  { env := { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
             database := none, liveKey := none, uses := .store }
    config
    sessionKey := .of "the key of the test, thirty-two bytes or more of it".toUTF8
    oauthKey := .of "shelf-test-oauth-key, thirty-two bytes or more of it".toUTF8
    bucket := { name := "shelf", region := "us-east-1", endpoint := { host := "s3.test" } }
    creds := { accessKeyId := "AKIDTEST", secretAccessKey := ⟨"secret"⟩ }
    providers := [] }

/-- The routes' settings at `testOrigin`, with a provider `id` to link to. -/
def settings : Settings :=
  { testSetup.settings testOrigin with providers := [⟨"id", by decide⟩] }

/-- The key the tests' sessions and form tokens are sealed with. -/
def keys : Auth.Keys := settings.keys

/-- The sign-in at `testOrigin`, with no provider: the Loopback and model tests sign in by cookie. -/
def noSignIn : OAuth.SignIn.Config := testSetup.signIn testOrigin

/-- The member who uploads in the tests. -/
def alice : Member := ⟨"https://issuer.test", "alice"⟩
/-- Another member, whose requests must not touch alice's uploads. -/
def bob : Member := ⟨"https://issuer.test", "bob"⟩

/-- Seeded session id for `alice` (negative so `freshId` starting at `1` draws `file1` first). -/
def aliceSid : SessionId := ⟨-1⟩
/-- Seeded session id for `bob`. -/
def bobSid : SessionId := ⟨-2⟩

/-- The default seeded session id for a test member. -/
def sidOf (who : Member) : SessionId :=
  if who == alice then aliceSid else bobSid

/-- The session claim for `who` under `sid`. -/
def claimOf (who : Member) (sid : SessionId := sidOf who) : SessionClaim :=
  { session := sid, member := who }

/-- `who`'s session token under `sid`, good until far past any test. -/
def session? (who : Member) (sid : SessionId := sidOf who) : Option String :=
  sessionBox.box keys 4_000_000_000 (claimOf who sid)

/-- The headers of a request from the shelf's page by `who`, signed in under `sid`: the session's
cookie (`setupTests` asks that each member's seals) and the shelf's origin. -/
def as (who : Member) (from_ : String := testOrigin) (sid : SessionId := sidOf who) :
    List (String × String) :=
  ((session? who sid).map fun token => ("cookie", Http.cookieHeader [(settings.session.cookieName, token)])).toList
    ++ [("origin", from_)]

/-- A form post of `route` at `a` by `who` under `sid`, from `from_`, with that session's CSRF token. -/
def post {α β : Type} (route : Route α β) (a : α) (b : β) (who : Member)
    (from_ : String := testOrigin) (sid : SessionId := sidOf who) : Request :=
  route.formRequest a b [("csrf", Auth.formToken keys (claimOf who sid).key)] (as who from_ sid)

/-- A database with open sessions for `alice` (`aliceSid`) and `bob` (`bobSid`) at `at_s`, and
no uploads. -/
def seededDb (at_s : Int64 := 0) : ShelfDb :=
  { ShelfDb.empty with
    sessions :=
      ((ShelfDb.empty.sessions.upsert aliceSid.val
          { id := aliceSid.val, user := alice.key, started_s := at_s, used_s := at_s }).upsert
        bobSid.val
          { id := bobSid.val, user := bob.key, started_s := at_s, used_s := at_s }) }

/-- The id the store draws first: the first upload's. -/
def file1 : FileId := ⟨1⟩

/-- The store's answer to every call: `head`, or none. -/
def store (head : Option Head) : Mem.Held (Rpc.Calls ShelfCall ShelfReply) :=
  Mem.held <| Rpc.Fake.stateless fun c => match c.request with
    | .head _ => (head.map (.answer ∘ .head)).getD .unknown
    | .oauth _ => .unknown

/-- The shelf in `Loopback`, from `seededDb 1_700_000_000` (matching `Loopback`'s clock, with open
sessions for `alice` and `bob` and no uploads), the store answering every `HEAD` with `head`. -/
def shelf (head : Option Head) : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Loopback.ofSchema (router config settings noSignIn) (cmdHandler config).run
    (seededDb 1_700_000_000) (store head)

/-! ## The model check: requests through `Web.router` composed with `Outside.ObjectStore.server` -/

instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- Bob's delete of alice's file, which must never take it off. -/
def bobDeletes : Request := post Routes.delete file1 () bob
/-- Alice's delete of her own file. -/
def aliceDeletes : Request := post Routes.delete file1 () alice

/-- The requests that start concurrently with `begin` in `checked`. -/
def requests : List Request :=
  [post Routes.begin () () alice, bobDeletes, aliceDeletes]

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .delete _ file => do
      if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq file) then
        let _ ← ShelfDb.uploadsRef.deleteWhere (uploads.col.id.eq file)
        return .deleted
      else return .refused
    | cmd => (cmdHandler config).run cmd

/-- What the model check runs: alice begins an upload, and once `begin` returns `303`, her browser
posts its bytes through the signed form via `Task.upload` (a `granted` put in
`Outside.ObjectStore.server`), posts `uploaded`, and concurrently bob tries to delete it and alice
deletes it, alongside a prune of pending uploads begun before `1`; with a crash and a call not
answered, and `Outside.ObjectStore.server` answering `head` with stored or missing. -/
def checked : Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer Nat StoreState Empty :=
  { service config settings noSignIn
      [.request (post Routes.begin () () alice), .prune 1]
      [.head (.stored ⟨12, by decide⟩), .head .missing]
      { crashes := 1, callUnknowns := 1 }
      (db := seededDb) with
    keep := fun
      | .upload .. | .put .. | .deleteObject _ | .signIn .. | .pruneSessions _ => false
      | .request r => r != post Routes.begin () () alice
      | .prune _ => true
    follow := fun x r =>
      if x == .request (post Routes.begin () () alice) && r == 303 then
        [.upload file1 ⟨12, by decide⟩,
         .request (post Routes.uploaded file1 () alice),
         .request bobDeletes,
         .request aliceDeletes]
      else [] }

/-- A focused scenario with an outside `put`, an outside bucket `delete`, and all store/call faults:
alice begins an upload, and once `begin` returns `303`, an object is put and settles (`put` +
`.stored`), alice lists it, and an outside client deletes the object in the bucket (`deleteObject`
+ `.deleted`). Because the `put` settles before the `delete`,
`s.outside.possible (objectKey file1)` reaches `[none]` (deterministically absent) while `file1`
stays listed with a size. -/
def withBucketDelete :
    Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer Nat StoreState Empty :=
  { service config settings noSignIn
      [.request (post Routes.begin () () alice)]
      [.head (.stored ⟨12, by decide⟩), .head .missing, .stored, .deleted]
      { crashes := 1, storeFails := 1, storeUnknowns := 1, callUnknowns := 1 }
      (db := seededDb) with
    keep := fun _ => false
    follow := fun x r =>
      if x == .request (post Routes.begin () () alice) && r == 303 then
        [.put file1 ⟨12, by decide⟩,
         .request (post Routes.uploaded file1 () alice),
         .deleteObject file1]
      else [] }

/-- Run a `Task` observing `(status, location)` on HTTP responses so model checks can distinguish
a redirect home (`Location: /`) from a redirect to an upload page (`Location: /files/<id>`). -/
def Task.runWithLocation (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Task → Workflow ShelfDb ShelfError StoreCall StoreAnswer (Nat × Option String)
  | .request r => route config s signIn (fun resp => (resp.status, resp.header? "location")) r
  | .prune cutoff_ms => .txn (prunePending cutoff_ms) fun o => .done (pruned o, none)
  | .pruneSessions cutoff_ms =>
    .txn (Auth.Rows.Sessions.pruneBefore ShelfDb.sessionsRef (cutoff_ms / 1000)) fun o =>
      .done (pruned o, none)
  | .signIn who at_s => .txn (openSession who at_s) fun o =>
      .done (match o with | .ok _ => 0 | _ => 503, none)
  | .upload file bytes => .call (some (.granted (objectKey file) bytes)) 0 fun _ => .done (0, none)
  | .put file bytes => .call (some (.put (objectKey file) bytes)) 0 fun _ => .done (0, none)
  | .deleteObject file => .call (some (.delete (objectKey file))) 0 fun _ => .done (0, none)

/-- A focused sign-in + upload + sign-out scenario from the empty database: alice opens a session
(`Task.signIn`, drawing session id `1`), begins and uploads a file (id `2`), signs out
(`POST /sign-out`, deleting session `1`), and tries to begin another upload with the revoked
session cookie, which redirects home (`303` to `/`) without creating a new upload. -/
def withSignOut :
    Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer (Nat × Option String) StoreState Empty :=
  let sid1 : SessionId := ⟨1⟩
  let file2 : FileId := ⟨2⟩
  let beginReq := post Routes.begin () () alice (sid := sid1)
  let signOutReq := post Routes.signOut () () alice (sid := sid1)
  let afterSignOutBegin := { beginReq with headers := ("x-after-signout", "1") :: beginReq.headers }
  { task := Task.runWithLocation config settings noSignIn
    db := ShelfDb.empty
    todo := [.signIn alice 0]
    outside := objectStore
    answers _ _ := [.head (.stored ⟨12, by decide⟩), .head .missing]
    faults := { crashes := 1, callUnknowns := 1 }
    keep := fun
      | .request r => r == signOutReq || r == afterSignOutBegin
      | _ => false
    follow := fun x r =>
      if x == .signIn alice 0 && r == (0, none) then
        [.request beginReq, .request signOutReq]
      else if x == .request beginReq && r == (303, some (Routes.upload.link file2)) then
        [.upload file2 ⟨12, by decide⟩, .request (post Routes.uploaded file2 () alice (sid := sid1))]
      else if x == .request signOutReq && r == (303, some (Routes.home.link ())) then
        [.request afterSignOutBegin]
      else [] }

/-- The model check of `app` against `properties` and the two members' own. -/
def search (app : Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer Nat StoreState Empty) :=
  Check.search (Service.model app)
    (properties config ++
      [ .always "no request of bob's takes alice's file off" fun s => !s.results.contains (.request bobDeletes, 303),
        .sometimes "alice takes her file off" fun s => s.results.contains (.request aliceDeletes, 303) ])
    { states_max := 350000 } Check.Service.Label.kind

/-- The model check of `checked`. -/
def modelCheck : IO Testing.Result := do
  let report := search checked
  return .check "shelf in the service model: an id is one member's, the shelf holds at most maxFiles \
    uploads, every listed upload was answered present by a head, and no request of another member's \
    deletes a file, with a browser upload, a prune, a crash and a call not answered"
    report (report.render (fun _ => "") reprStr)

/-- The model check of `withBucketDelete`: `storedHeldSent` holds across crashes, store faults,
call unknowns, and an outside bucket delete, while a listed file can remain listed even when the
object is deterministically absent (`possible == [none]`) after a delete. -/
def bucketDeleteCheck : IO Testing.Result := do
  let report := Check.search (Service.model withBucketDelete)
    [ (shelfInv config).always (·.db),
      .always "every listed upload was answered present by a head, so a put was sent under its key"
        storedHeldSent,
      .sometimes "an upload is listed when put and head succeed" fun s =>
        s.db.uploads.rows.any (·.state matches .stored _),
      .sometimes "a listed upload stays listed even after an outside delete leaves it absent in the bucket"
        fun s =>
          s.db.uploads.rows.any (fun u => u.id == file1 && (u.state matches .stored _))
            && s.outside.possible (objectKey file1) == [none] ]
    { states_max := 250000 } Check.Service.Label.kind
  return .check "shelf with Outside.ObjectStore: listed uploads were answered present by a head \
    across crashes, store/call faults and an outside delete"
    report (report.render (fun _ => "") reprStr)

/-- The model check of `withSignOut`: exercises sign-in (`openSession`), upload, `POST /sign-out`,
and rejecting a revoked session cookie (asserting `303` to `/` and no new upload created) under
crashes and unanswered calls. -/
def signOutCheck : IO Testing.Result := do
  let sid1 : SessionId := ⟨1⟩
  let file2 : FileId := ⟨2⟩
  let homeLoc := some (Routes.home.link ())
  let signOutReq := post Routes.signOut () () alice (sid := sid1)
  let beginReq := post Routes.begin () () alice (sid := sid1)
  let afterSignOutBegin := { beginReq with headers := ("x-after-signout", "1") :: beginReq.headers }
  let report := Check.search (Service.model withSignOut)
    [ (shelfInv config).always (·.db),
      .always "every listed upload was answered present by a head, so a put was sent under its key"
        fun s => s.db.uploads.rows.all fun u =>
          match u.state with
          | .pending => true
          | .stored _ =>
            s.outside.held.contains (objectKey u.id) && s.outside.sent.any (·.1 == objectKey u.id),
      .always "once sign-out commits (303 to /), session 1 is deleted from the database" fun s =>
        !s.results.contains (.request signOutReq, (303, homeLoc)) || s.db.sessions.get sid1.val == none,
      .always "revoked-cookie POST /files never redirects to an upload page and creates no new upload" fun s =>
        (s.results.all fun (t, r) => t != .request afterSignOutBegin || r == (303, homeLoc))
          && s.db.uploads.rows.all (fun u => u.id == file2),
      .sometimes "alice signs in and lists an upload" fun s =>
        s.db.uploads.rows.any (·.state matches .stored _),
      .sometimes "alice signs out and a subsequent POST /files with her revoked cookie redirects home (303 to /) with no new upload" fun s =>
        s.results.contains (.request signOutReq, (303, homeLoc))
          && s.results.contains (.request afterSignOutBegin, (303, homeLoc))
          && s.db.sessions.get sid1.val == none
          && s.db.uploads.rows.all (fun u => u.id == file2) ]
    { states_max := 250000 } Check.Service.Label.kind
  return .check "shelf sign-in + upload + sign-out in the service model: sign-out deletes the \
    session row and rejects subsequent requests with that cookie (303 to /, no new upload)"
    report (report.render (fun _ => "") reprStr)

/-- The model check catches seeded bugs: (1) a delete that takes off whoever asks, and (2) an
`uploaded` handler that lists a file without asking the object store (`head`). -/
def seededCaught : IO (List (String × Bool)) := do
  let routesBug : Service.Routes ShelfDb ShelfError ShelfCmd StoreCall StoreAnswer ShelfCall ShelfReply :=
    { routes config with cmd := fun c => buggy.run c }
  let deleteReport := search { checked with task := fun
    | .request r => routesBug.decide (router config settings noSignIn) (·.status) r
    | t => checked.task t }
  -- Seeded bug: `uploaded` records a size directly without calling `head` on `objectStore`.
  let noHeadApp : Service.Setup Task ShelfDb ShelfError StoreCall StoreAnswer Nat StoreState Empty :=
    { service config settings noSignIn
        [.request (post Routes.begin () () alice), .request (post Routes.uploaded file1 () alice)]
        [.head (.stored ⟨12, by decide⟩), .head .missing]
        {}
        (db := seededDb) with
      task := fun
        | .request r =>
          if r == post Routes.uploaded file1 () alice then
            .txn (seen alice file1 (.stored ⟨12, by decide⟩)) fun _ => .done 303
          else route config settings noSignIn (·.status) r
        | t => Task.run config settings noSignIn t }
  let noHeadReport := Check.search (Service.model noHeadApp)
    [.always "every listed upload was answered present by a head, so a put was sent under its key"
      storedHeldSent]
    { states_max := 50000 } Check.Service.Label.kind
  return [
    ("shelf: the model check catches a delete that takes off whoever asks", !deleteReport.passed),
    ("shelf: the model check catches listing a file without a head check", !noHeadReport.passed)
  ]

end Shelf.Tests
