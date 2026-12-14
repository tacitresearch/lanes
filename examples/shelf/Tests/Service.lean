import Lanes.Check
import Lanes.Testing
import Shelf.Model
import Shelf.Serve

/-!
The shelf the tests run: its settings, two members and their signed-in requests, and the model
check of requests through `Web.router`, with a seeded bug it must catch. `Proofs/Checked.lean` imports
it, so the theorems are of these runs.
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

/-- `who`'s session token, good until far past any test. -/
def session? (who : Member) : Option String := sessionBox.box keys 4_000_000_000 who

/-- The headers of a request from the shelf's page by `who`, signed in: the session's cookie
(`setupTests` asks that each member's seals) and the shelf's origin. -/
def as (who : Member) (from_ : String := testOrigin) : List (String × String) :=
  ((session? who).map fun token => ("cookie", Http.cookieHeader [(settings.session.cookieName, token)])).toList
    ++ [("origin", from_)]

/-- A form post of `route` at `a` by `who`, from `from_`, with `who`'s CSRF token. -/
def post {α β : Type} (route : Route α β) (a : α) (b : β) (who : Member) (from_ : String := testOrigin) :
    Request :=
  route.formRequest a b [("csrf", Auth.formToken keys who.key)] (as who from_)

/-- The id the store draws first: the first upload's. -/
def file1 : FileId := ⟨1⟩

/-- The store's answer to every call: `head`, or none. -/
def store (head : Option Head) : Nat → ShelfCall → Nat → Rpc.Reply ShelfReply
  | _, .head _, _ => (head.map (.answer ∘ .head)).getD .unknown
  | _, .oauth _, _ => .unknown

/-- The shelf in `Loopback`, from the empty database, the store answering every `HEAD` with
`head`. -/
def shelf (head : Option Head) : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Loopback.ofSchema (router config settings noSignIn) (cmdHandler config).run ShelfDb.empty (store head)

/-! ## The model check: requests through `Web.router` -/

instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- Bob's delete of alice's file, which must never take it off. -/
def bobDeletes : Request := post Routes.delete file1 () bob
/-- Alice's delete of her own file. -/
def aliceDeletes : Request := post Routes.delete file1 () alice

/-- The requests the model check interleaves. -/
def requests : List Request :=
  [post Routes.begin () () alice, post Routes.uploaded file1 () alice, bobDeletes, aliceDeletes]

/-- The seeded bug: a delete takes the file off whoever asks. -/
def buggy : CmdHandler ShelfDb ShelfError ShelfCmd where
  run
    | .delete _ file => do
      if ← ShelfDb.uploadsRef.existsWhere (uploads.col.id.eq file) then
        let _ ← ShelfDb.uploadsRef.deleteWhere (uploads.col.id.eq file)
        return .deleted
      else return .refused
    | cmd => (cmdHandler config).run cmd

/-- What the model check runs: alice begins an upload and lists it, bob deletes it, alice deletes
it, and the pending uploads begun before `1` are pruned; with a crash and a call not answered, and
the store answering that it holds the file or that it does not. -/
def checked : Service.Setup Task ShelfDb ShelfError Unit Head Nat Unit Empty :=
  service config settings noSignIn (requests.map .request ++ [.prune 1]) [.stored ⟨12, by decide⟩, .missing]
    { crashes := 1, callUnknowns := 1 }

/-- The model check of `app` against `properties` and the two members' own. -/
def search (app : Service.Setup Task ShelfDb ShelfError Unit Head Nat Unit Empty) :=
  Check.search (Service.model app)
    (properties config ++
      [ .always "no request of bob's takes alice's file off" fun s => !s.results.contains (.request bobDeletes, 303),
        .sometimes "alice takes her file off" fun s => s.results.contains (.request aliceDeletes, 303) ])
    { states_max := 250000 } Check.Service.Label.kind

/-- The model check of `checked`. -/
def modelCheck : IO Testing.Result := do
  let report := search checked
  return .check "shelf in the service model: an id is one member's, the shelf holds at most maxFiles \
    uploads, and no request of another member's deletes a file, with a prune, a crash and a call \
    not answered" report (report.render (fun _ => "") reprStr)

/-- The model check of `checked` with `buggy` for its commands: it must fail. -/
def seededCaught : IO (List (String × Bool)) := do
  let routes : Service.Routes ShelfDb ShelfError ShelfCmd Unit Head ShelfCall ShelfReply :=
    { routes config with cmd := fun c => buggy.run c }
  let report := search { checked with task := fun
    | .request r => routes.decide (router config settings noSignIn) (·.status) r
    | t => checked.task t }
  return [("shelf: the model check catches a delete that takes off whoever asks", !report.passed)]

end Shelf.Tests
