import Lanes.Check
import Lanes.Testing
import Lanes.Services.S3.Testing
import Shelf.Migrations
import Shelf.Model
import Shelf.Serve

/-!
`lake test` for `examples/shelf`: the proofs built, then pure `Loopback` tests of every route
with sealed session cookies and the store's answers stubbed, what `main` reads and builds from
its environment, the whole flow served against the test kit's fake OIDC provider and fake S3,
and last the model check of requests through `router`, with a seeded bug it must catch.
-/

namespace Shelf.Tests

open Lanes Lanes.Db Lanes.Http Lanes.Check Lanes.Testing Std.Async

/-! ## A shelf to test -/

def origin : String := "http://shelf.test"

def config : Config := { maxFiles := 1, length := ⟨1, 1024, by decide, by decide⟩ }

def keys : Auth.Keys := .of (.of "the key of the test, thirty-two bytes or more of it".toUTF8)

def settings : Settings :=
  { keys, origin, providers := [⟨"id", by decide⟩]
    bucket := { name := "shelf", region := "us-east-1", endpoint := { host := "s3.test" } }
    creds := { accessKeyId := "AKIDTEST", secretAccessKey := ⟨"secret"⟩ } }

/-- A sign-in with no provider: the Loopback and model tests sign in by cookie. -/
def noSignIn : OAuth.SignIn.Config :=
  { providers := [], key := .of "shelf-test-oauth-key, thirty-two bytes or more of it".toUTF8 }

def alice : Member := Member.of "https://issuer.test" "alice"
def bob : Member := Member.of "https://issuer.test" "bob"

/-- The headers of a request from the shelf's page by `who`, signed in: the session's cookie and
the shelf's origin. -/
def as (who : Member) (from_ : String := origin) : List (String × String) :=
  [("cookie", s!"{settings.cookieName}={(sessionBox.box keys 4_000_000_000 who).getD ""}"),
   ("origin", from_), ("content-type", "application/x-www-form-urlencoded")]

/-- The form `who`'s page posts: the session's CSRF token. -/
def tokenOf (who : Member) : ByteArray := (encodeForm [("csrf", Auth.formToken keys who.key)]).toUTF8

/-- A form post of `route` at `a` by `who`, from `from_`, with `who`'s token. -/
def post {α β : Type} (route : Route α β) (a : α) (b : β) (who : Member) (from_ : String := origin) :
    Request :=
  route.request a b (as who from_) (tokenOf who)

def file1 : FileId := ⟨1⟩

/-- The store's answer to every call: `head`, or none. -/
def store (head : Option Head) : Nat → ShelfCall → Nat → Rpc.Reply ShelfReply
  | _, .head _, _ => (head.map (.answer ∘ .head)).getD .unknown
  | _, .oauth _, _ => .unknown

def shelf (head : Option Head) : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Loopback.ofSchema (router config settings noSignIn) (cmdHandler config).run ShelfDb.empty (store head)

/-! ## Pure `Loopback` tests -/

/-- The forms of a page whose `action` is `route`'s link at `a`. -/
def formsTo {α β : Type} (page : Response) (route : Route α β) (a : α) : Nat :=
  ((tags (text page)).filter fun t => t.name == "form" && t.attr? "action" == some (route.link a)).length

open Http.Loopback (fetch peek) in
def loopback : List (String × Bool) :=
  (shelf (some (.stored ⟨12, by decide⟩))).session do
    let signedOut ← fetch (Routes.home.request () ())
    let css ← fetch stylesheet.request
    let js ← fetch uploadScript.request
    let anonBegin ← fetch (Routes.begin.request () () [("origin", origin)])
    let forged ← fetch (Routes.begin.request () () (as alice) (encodeForm [("csrf", "forged")]).toUTF8)
    let crossSite ← fetch (post Routes.begin () () alice "https://evil.example")
    let began ← fetch (post Routes.begin () () alice)
    let full ← fetch (post Routes.begin () () bob)
    let unknown ← peek fun lb => ({ lb with runCall := store none }.send (post Routes.uploaded file1 () alice)).2
    let missing ← peek fun lb => ({ lb with runCall := store (some .missing) }.send (post Routes.uploaded file1 () alice)).2
    let notBegun ← fetch (post Routes.uploaded file1 () bob)
    let listed ← fetch (post Routes.uploaded file1 () alice)
    let alicePage ← fetch (Routes.home.request () () (as alice))
    let bobPage ← fetch (Routes.home.request () () (as bob))
    let notTheirs ← fetch (post Routes.delete file1 () bob)
    let wrongMethod ← fetch { Routes.delete.request file1 () (as alice) with method := .get }
    let noId ← fetch { post Routes.delete file1 () alice with path := ["files", "one", "delete"] }
    let deleted ← fetch (post Routes.delete file1 () alice)
    let gone ← fetch (Routes.home.request () () (as alice))
    let signedOutAgain ← fetch (post Routes.signOut () () alice)
    return [
      ("shelf: signed out, GET / links each provider's sign-in, and the stylesheet and the deferred script it loads are served",
        signedOut.status == 200 && shows (text signedOut) s!"href=\"{Routes.signIn.link ⟨"id", by decide⟩}\""
          && shows (text signedOut) s!"href=\"{stylesheet.url}\"" && css.status == 200
          && shows (text signedOut) s!"<script src=\"{uploadScript.url}\" defer=\"defer\">"
          && js.status == 200 && shows (text js) "dataset.then"),
      ("shelf: a write signed out is sent home (303)",
        anonBegin.status == 303 && anonBegin.header? "location" == some (Routes.home.link ())),
      ("shelf: a write with a forged token, or from another site, is refused (403)",
        forged.status == 403 && crossSite.status == 403),
      ("shelf: POST /files answers the form that posts the file to the store, under files/<id>, and the form that lists it",
        began.status == 200 && (form? (some began) uploadFormId).any (·.fields.contains ("key", (objectKey file1).val))
          && formsTo began Routes.uploaded file1 == 1),
      ("shelf: a full shelf takes no upload (409)", full.status == 409),
      ("shelf: when the store gives no answer, whether it holds the file is not known (504)",
        unknown.status == 504 && shows (text unknown) "Not known"),
      ("shelf: a file the store does not hold is not listed (409)", missing.status == 409),
      ("shelf: an upload another member began is not theirs to list (409)", notBegun.status == 409),
      ("shelf: a file the store holds is listed (303), and every member sees it with its size",
        listed.status == 303 && shows (text bobPage) "File 1" && shows (text bobPage) "12 bytes"),
      ("shelf: only its uploader's page has the file's Delete button",
        formsTo alicePage Routes.delete file1 == 1 && formsTo bobPage Routes.delete file1 == 0),
      ("shelf: another member's delete is refused (403)", notTheirs.status == 403),
      ("shelf: GET on a POST route is 405, and an id that is no number is 404",
        wrongMethod.status == 405 && noId.status == 404),
      ("shelf: its uploader deletes it (303), and it is gone",
        deleted.status == 303 && formsTo gone Routes.delete file1 == 0 && !shows (text gone) "File 1"),
      ("shelf: signing out sends home and clears the session's cookie",
        signedOutAgain.status == 303
          && signedOutAgain.headers.any fun (n, v) => n == "set-cookie"
            && v.startsWith s!"{settings.cookieName}=;" && (v.splitOn "Max-Age=0").length == 2) ]

/-! ## What `main` reads and builds -/

def vars (extra : Environment.Vars := []) : Environment.Vars :=
  extra ++ [ ("SHELF_SESSION_KEY", "shelf-test-session-key, thirty-two bytes or more"),
    ("SHELF_OAUTH_KEY", "shelf-test-oauth-key, thirty-two bytes or more of it"),
    ("AWS_SECRET_ACCESS_KEY", "secret"),
    ("GOOGLE_CLIENT_ID", "id"), ("GOOGLE_CLIENT_SECRET", "secret") ]

/-- The problems `setup` reads in `vars`, rendered. -/
def problems (vs : Environment.Vars) : List String :=
  match Environment.read setup vs with
  | .ok _ => []
  | .error ps => ps.map (·.render)

/-- Whether every part of the setup that names an origin names `origin`. -/
def bootAt (origin : String) (s : Setup) : Bool :=
  let signIn := s.signIn origin
  (s.settings origin).origin == origin && !signIn.providers.isEmpty
    && signIn.providers.all (·.2.redirect == origin ++ Routes.callback.link ⟨"google", by decide⟩)
    && signIn.secure == origin.startsWith "https:"

def setupTests : List (String × Bool) :=
  match Environment.read setup (vars [("SHELF_MAX_FILES", "7")]) with
  | .error _ => [("shelf: setup reads its environment", false)]
  | .ok s =>
  [ ("shelf: the origin names the sign-in's redirects, the settings and the cookies' Secure",
      bootAt "http://127.0.0.1:9000" s && bootAt "https://shelf.example" s),
    ("shelf: SHELF_MAX_FILES is the one Config's, and one out of 1 to the scan's limit is refused",
      s.config.maxFiles == 7 && 
        problems (vars [("SHELF_MAX_FILES", "0")]) == ["SHELF_MAX_FILES=\"0\": not at least 1"]),
    ("shelf: a session key shorter than 32 bytes is refused without being shown",
      problems (vars [("SHELF_SESSION_KEY", "dev-session")])
        == ["SHELF_SESSION_KEY: shorter than 32 bytes (a secret, not shown)"]),
    ("shelf: a client id without its secret, or a secret without its id, is refused, naming the one unset",
      problems (vars [("GITHUB_CLIENT_ID", "id")]) == ["GITHUB_CLIENT_SECRET: set with GITHUB_CLIENT_ID, or neither"]
        && problems (vars [("GITHUB_CLIENT_SECRET", "secret")]) == ["GITHUB_CLIENT_ID: set with GITHUB_CLIENT_SECRET, or neither"]),
    ("shelf: with neither key set, each is named unset and no clash is said",
      problems [("AWS_SECRET_ACCESS_KEY", "secret")] == ["SHELF_SESSION_KEY is not set", "SHELF_OAUTH_KEY is not set"]),
    ("shelf: an OAuth key the same as the session key is refused without either being shown",
      problems (vars [("SHELF_OAUTH_KEY", "shelf-test-session-key, thirty-two bytes or more")])
        == ["SHELF_OAUTH_KEY: the same as SHELF_SESSION_KEY: they must differ"]),
    ("shelf: one subject at two issuers is two members",
      Member.of "https://a.example" "x" != Member.of "https://b.example" "x"
        && Member.of "a b" "c" != Member.of "a" "b c"),
    ("shelf: the migrations make ShelfDb.schema",
      let made := migrations.foldl (fun s m => m.schema s) []
      made.length == ShelfDb.schema.length && ShelfDb.schema.all made.contains) ]

/-! ## Served, against the fake OIDC provider and the fake S3 -/

def googleUser (subject : String) : Testing.OAuth.User := { subject }

/-- The id an upload page's listing form names. -/
def fileOf (page : Option Response) : Option FileId := do
  let f ← form? page uploadedFormId
  let (file, _) ← Routes.uploaded.match? { method := .post, path := segments f.action }
  return file

def flow (s3 : Testing.S3.Fake) (creds : SigV4.Credentials) (provider : Testing.OAuth.Fake) :
    Async (List (String × Bool)) := do
  let s : Settings := { settings with bucket := s3.bucket, creds }
  let signIn : OAuth.SignIn.Config :=
    { providers := [(provider.oidc "id", provider.client origin "id")], key := noSignIn.key
      secure := false, http := { timeout_ms := 5000 } }
  let started ← OAuth.SignIn.start signIn
  let rows ← Db.Memory.Database.new (migrations := migrations)
  let .ok () ← rows.declareSchema ShelfDb.schema
    | return [("shelf: schema declared on the store in memory", false)]
  let config : Config := { config with maxFiles := 100 }
  let start := App.start (writes config) (router config s signIn) (rows.store ShelfDb ShelfError) { port := 0 }
    (opts := ({ call := performCall s started } : Http.RouterOptions ShelfCall ShelfReply))
  let server ← start
  let a ← Browser.new server.port origin
  let b ← Browser.new server.port origin
  let _ ← Testing.OAuth.signIn a provider "id" (googleUser "alice")
  let _ ← Testing.OAuth.signIn b provider "id" (googleUser "bob")
  let shelfPage ← a.get (Routes.home.path.print ())
  let page ← a.submit shelfPage (Routes.begin.path.print ())
  let upload := form? page uploadFormId
  let posted ← Testing.S3.postForm ((upload.map (·.action)).getD "") ((upload.map (·.fields)).getD [])
    "twelve bytes".toUTF8
  let file := (fileOf page).getD ⟨-1⟩
  let listed ← a.submit page (Routes.uploaded.path.print file)
  let seenByBob ← b.get (Routes.home.path.print ())
  let link := ((tags (text seenByBob)).find? (·.name == "a")).bind (·.attr? "href")
  let fetched ← Testing.S3.follow (link.getD "") .get
  let big ← a.submit shelfPage (Routes.begin.path.print ())
  let bigUpload := form? big uploadFormId
  let tooLarge ← Testing.S3.postForm ((bigUpload.map (·.action)).getD "") ((bigUpload.map (·.fields)).getD [])
    (ByteArray.mk (Array.replicate 2048 0))
  let bigChecked ← a.submit big (Routes.uploaded.path.print ((fileOf big).getD ⟨-1⟩))
  server.stop
  let again ← start
  let a := a.at again.port
  let afterRestart ← a.get (Routes.home.path.print ())
  let deleted ← a.submit afterRestart (Routes.delete.path.print file)
  again.stop
  return [
    ("shelf: signed in by the provider, the store takes the file the form posts", status posted == 204),
    ("shelf: the store holds it, so it is listed, and another member's link gets its bytes",
      status listed == 303 && shows seenByBob s!"File {file.val}" && shows seenByBob "12 bytes"
        && (fetched.map (·.body) == some "twelve bytes".toUTF8)),
    ("shelf: the store refuses a file over the policy's size, and so it is not listed",
      Testing.S3.code tooLarge == "EntityTooLarge" && status bigChecked == 409),
    ("shelf: the shelf is in the store: after a restart its uploader deletes the file",
      shows afterRestart s!"File {file.val}" && status deleted == 303 && !shows deleted s!"File {file.val}") ]

def live : Async (List (String × Bool)) := do
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "shelf: the flow end to end" .openssl
  let creds : SigV4.Credentials := { accessKeyId := "AKIDTUTORIAL", secretAccessKey := ⟨"secret"⟩ }
  let s3 ← Testing.S3.Fake.start creds
  let provider ← Testing.OAuth.Fake.start
  try flow s3 creds provider
  finally
    s3.stop
    provider.stop

/-! ## The model check: requests through `router` -/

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

def modelReport (handler : CmdHandler ShelfDb ShelfError ShelfCmd) :=
  let app := service config settings noSignIn requests [.stored ⟨12, by decide⟩, .missing]
    { crashes := 1, callUnknowns := 1 }
  let routes : Service.Routes ShelfDb ShelfError ShelfCmd Unit Head ShelfCall ShelfReply :=
    { routes config with cmd := fun c => handler.run c }
  Check.search (Service.model { app with task := routes.decide (router config settings noSignIn) (·.status) })
    (properties ++
      [ .always "no request of bob's takes alice's file off" fun s => !s.results.contains (bobDeletes, 303),
        .sometimes "alice takes her file off" fun s => s.results.contains (aliceDeletes, 303) ])
    { states_max := 250000 } Check.Service.Label.kind

end Shelf.Tests

open Lanes.Testing Shelf.Tests in
def main (args : List String) : IO UInt32 := do
  let proofs ← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms", "Proofs.Checked"]
  let liveResults ← live.block
  let fixed := modelReport (Shelf.cmdHandler config)
  let seeded := modelReport buggy
  report args <|
    [proofs] ++ Result.tests (loopback ++ setupTests ++ liveResults) ++
    [ Result.check "shelf in the service model: an id is one member's and no request of another member's deletes a file, with a crash and a call not answered" fixed
        (fixed.render (fun _ => "") reprStr) ] ++
    Result.tests [("shelf: the model check catches a delete that takes off whoever asks", !seeded.passed)]
