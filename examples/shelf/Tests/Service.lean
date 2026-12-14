import Lanes.Check
import Lanes.Testing
import Shelf.Model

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

def config : Config := { maxFiles := 1, length := ⟨1, 1024, by decide, by decide⟩ }

def keys : Auth.Keys := .of (.of "the key of the test, thirty-two bytes or more of it".toUTF8)

def settings : Settings :=
  { keys, origin := testOrigin, providers := [⟨"id", by decide⟩]
    bucket := { name := "shelf", region := "us-east-1", endpoint := { host := "s3.test" } }
    creds := { accessKeyId := "AKIDTEST", secretAccessKey := ⟨"secret"⟩ } }

/-- A sign-in with no provider: the Loopback and model tests sign in by cookie. -/
def noSignIn : OAuth.SignIn.Config :=
  { providers := [], key := .of "shelf-test-oauth-key, thirty-two bytes or more of it".toUTF8 }

def alice : Member := Member.of "https://issuer.test" "alice"
def bob : Member := Member.of "https://issuer.test" "bob"

/-- The headers of a request from the shelf's page by `who`, signed in: the session's cookie and
the shelf's origin. -/
def as (who : Member) (from_ : String := testOrigin) : List (String × String) :=
  [("cookie", s!"{settings.cookieName}={(sessionBox.box keys 4_000_000_000 who).getD ""}"),
   ("origin", from_), ("content-type", "application/x-www-form-urlencoded")]

/-- The form `who`'s page posts: the session's CSRF token. -/
def tokenOf (who : Member) : ByteArray := (encodeForm [("csrf", Auth.formToken keys who.key)]).toUTF8

/-- A form post of `route` at `a` by `who`, from `from_`, with `who`'s token. -/
def post {α β : Type} (route : Route α β) (a : α) (b : β) (who : Member) (from_ : String := testOrigin) :
    Request :=
  route.request a b (as who from_) (tokenOf who)

def file1 : FileId := ⟨1⟩

/-- The store's answer to every call: `head`, or none. -/
def store (head : Option Head) : Nat → ShelfCall → Nat → Rpc.Reply ShelfReply
  | _, .head _, _ => (head.map (.answer ∘ .head)).getD .unknown
  | _, .oauth _, _ => .unknown

def shelf (head : Option Head) : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Loopback.ofSchema (router config settings noSignIn) (cmdHandler config).run ShelfDb.empty (store head)

/-! ## The model check: requests through `Web.router` -/

instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

def bobDeletes : Request := post Routes.delete file1 () bob
def aliceDeletes : Request := post Routes.delete file1 () alice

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

/-- What the model check runs: alice begins an upload and lists it, bob deletes it, alice
deletes it, with a crash and a call not answered, and the store answering that it holds the
file or that it does not. -/
def checked : Service.Setup Request ShelfDb ShelfError Unit Head Nat Unit Empty :=
  service config settings noSignIn requests [.stored ⟨12, by decide⟩, .missing]
    { crashes := 1, callUnknowns := 1 }

/-- The model check of `app` against `properties` and the two members' own. -/
def search (app : Service.Setup Request ShelfDb ShelfError Unit Head Nat Unit Empty) :=
  Check.search (Service.model app)
    (properties ++
      [ .always "no request of bob's takes alice's file off" fun s => !s.results.contains (bobDeletes, 303),
        .sometimes "alice takes her file off" fun s => s.results.contains (aliceDeletes, 303) ])
    { states_max := 250000 } Check.Service.Label.kind

/-- The model check of `checked`. -/
def modelCheck : Testing.Result :=
  let report := search checked
  .check "shelf in the service model: an id is one member's and no request of another member's \
    deletes a file, with a crash and a call not answered" report (report.render (fun _ => "") reprStr)

/-- The model check of `checked` with `buggy` for its commands: it must fail. -/
def seededCaught : Bool :=
  let routes : Service.Routes ShelfDb ShelfError ShelfCmd Unit Head ShelfCall ShelfReply :=
    { routes config with cmd := fun c => buggy.run c }
  !(search { checked with task := routes.decide (router config settings noSignIn) (·.status) }).passed

end Shelf.Tests
