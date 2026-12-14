import Lanes.Check
import Lanes.Testing
import Lanes.Services.S3.Testing
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Shelf.Migrations
import Shelf.Serve
import Tests.Service

/-!
`lake test` for `examples/shelf`: the proofs built, then pure `Loopback` tests of every route
with sealed session cookies and the store's answers stubbed, what `main` reads and builds from
its environment, the whole flow served against the test kit's fake OIDC provider and fake S3,
and last the model check of requests through `Web.router` (`Tests/Service.lean`).
-/

namespace Shelf.Tests

open Lanes Lanes.Db Lanes.Http Lanes.Check Lanes.Testing Std.Async Shelf.Web

/-! ## Pure `Loopback` tests -/

open Lanes.Testing.Html

/-- Whether the page `r` has the form that submits to `route` at `a`. -/
def hasForm {ρ α β : Type} [Body ρ] (r : ρ) (route : Route α β) (a : α) : Bool :=
  Testing.page r fun p => (p.formFor? route a).isSome

/-- Whether the page `r` has no form that submits to `route` at `a`; `false` when it is no page. -/
def noForm {ρ α β : Type} [Body ρ] (r : ρ) (route : Route α β) (a : α) : Bool :=
  Testing.page r fun p => (p.formFor? route a).isNone

/-- The element of the page that names `file`: its link, or the line of a pending upload. -/
def fileEntry (p : Page) (file : FileId) : Option Element :=
  p.all.find? fun e => (e.tag == "a" || e.tag == "span") && e.text == s!"File {file.val}"

/-- Whether the page `r` lists `file`, and whether it does not; `false` when it is no page. -/
def lists {ρ : Type} [Body ρ] (r : ρ) (file : FileId) : Bool := Testing.page r fun p => (fileEntry p file).isSome
def listsNot {ρ : Type} [Body ρ] (r : ρ) (file : FileId) : Bool := Testing.page r fun p => (fileEntry p file).isNone

/-- What the upload page `r` posts the file to: the upload form's action and hidden fields. -/
def uploadOf {ρ : Type} [Body ρ] (r : ρ) : Option (String × List (String × String)) := do
  let f ← (← parse (text r)).byId uploadId
  let fields := (Node.elementsAll f.children).filterMap fun i => do
    guard (i.tag == "input" && i.attr? "type" == some "hidden")
    return (← i.attr? "name", (i.attr? "value").getD "")
  return ((f.attr? "action").getD "", fields)

open Http.Loopback (fetch peek) in
def loopback : List (String × Bool) :=
  (shelf (some (.stored ⟨12, by decide⟩))).session do
    let signedOut ← fetch (Routes.home.request () ())
    let css ← fetch stylesheet.request
    let js ← fetch uploadScript.request
    let anonBegin ← fetch (Routes.begin.request () () [("origin", testOrigin)])
    let forged ← fetch (Routes.begin.formRequest () () [("csrf", "forged")] (as alice))
    let crossSite ← fetch (post Routes.begin () () alice "https://evil.example")
    let began ← fetch (post Routes.begin () () alice)
    let pendingPage ← fetch (Routes.home.request () () (as alice))
    let pendingToBob ← fetch (Routes.home.request () () (as bob))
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
        signedOut.status == 200 && css.status == 200 && js.status == 200 && shows (text js) "dataset.then"
          && Testing.page signedOut fun p =>
            (p.elements "a").any (·.attr? "href" == some (Routes.signIn.link ⟨"id", by decide⟩))
              && (p.elements "link").any (·.attr? "href" == some stylesheet.url)
              && (p.elements "script").any fun e =>
                e.attr? "src" == some uploadScript.url && (e.attr? "defer").isSome),
      ("shelf: a write signed out is sent home (303)",
        anonBegin.status == 303 && anonBegin.header? "location" == some (Routes.home.link ())),
      ("shelf: a write with a forged token, or from another site, is refused (403)",
        forged.status == 403 && crossSite.status == 403),
      ("shelf: POST /files answers the form that posts the file to the store, under files/<id>, and the form that lists it",
        began.status == 200 && (uploadOf began).any (·.2.contains ("key", (objectKey file1).val))
          && Testing.page began fun p =>
            ((p.byId uploadId).any fun f => f.attr? "data-then" == some uploadedId.name
              && f.attr? "data-status" == some statusId.name)
            && (p.byId uploadedId).any fun f => f.submits == some (.post, Routes.uploaded.link file1)),
      ("shelf: an upload begun is on its member's page, not yet uploaded, with its Delete button, and on no other's",
        shows (text pendingPage) "not uploaded yet" && hasForm pendingPage Routes.delete file1
          && listsNot pendingToBob file1),
      ("shelf: a full shelf takes no upload (409)", full.status == 409),
      ("shelf: when the store gives no answer, whether it holds the file is not known (504)",
        unknown.status == 504 && shows (text unknown) "Not known"),
      ("shelf: a file the store does not hold is not listed (409)", missing.status == 409),
      ("shelf: an upload another member began is not theirs to list (409)", notBegun.status == 409),
      ("shelf: a file the store holds is listed (303), and every member sees it with its size",
        listed.status == 303 && lists bobPage file1 && shows (text bobPage) "12 bytes"),
      ("shelf: only its uploader's page has the file's Delete button",
        hasForm alicePage Routes.delete file1 && noForm bobPage Routes.delete file1),
      ("shelf: another member's delete is refused (403)", notTheirs.status == 403),
      ("shelf: GET on a POST route is 405, and an id that is no number is 404",
        wrongMethod.status == 405 && noId.status == 404),
      ("shelf: its uploader deletes it (303), and it is gone",
        deleted.status == 303 && noForm gone Routes.delete file1 && listsNot gone file1),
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
    && signIn.secure == Http.Origin.isSecure origin

def setupTests : List (String × Bool) :=
  match Environment.read setup (vars [("SHELF_MAX_FILES", "7")]) with
  | .error _ => [("shelf: setup reads its environment", false)]
  | .ok s =>
  [ ("shelf: the origin names the sign-in's redirects, the settings and the cookies' Secure",
      bootAt "http://127.0.0.1:9000" s && bootAt "https://shelf.example" s),
    ("shelf: SHELF_MAX_FILES is the one Config's, and one out of 1 to the scan's limit is refused",
      s.config.maxFiles.val == 7
        && problems (vars [("SHELF_MAX_FILES", "0")])
          == [s!"SHELF_MAX_FILES=\"0\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]
        && problems (vars [("SHELF_MAX_FILES", toString (Db.Sql.Scan.limit_max + 1))])
          == [s!"SHELF_MAX_FILES=\"{Db.Sql.Scan.limit_max + 1}\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]),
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
      memberOf { issuer := "https://a.example", subject := "x" }
          != memberOf { issuer := "https://b.example", subject := "x" }
        && memberOf { issuer := "a b", subject := "c" } != memberOf { issuer := "a", subject := "b c" }),
    ("shelf: the migrations make ShelfDb.schema",
      migrationsDeclare migrations ShelfDb.schema) ]

/-! ## Served, against the fake OIDC provider and the fake S3 -/

def googleUser (subject : String) : Testing.OAuth.User := { subject }

/-- The id an upload page's listing form names. -/
def fileOf (r : Option Response) : Option FileId := do
  let f ← (← parse (text r)).byId uploadedId
  let (file, _) ← Routes.uploaded.match? { method := .post, path := segments (← f.attr? "action") }
  return file

/-- The form of `page` that submits to `route` at `a`, sent with the session's CSRF token the
page carries, as a browser submits it. -/
def submit {α β : Type} (b : Browser) (page : Option Response) (route : Route α β) (a : α) (q : β) :
    Async (Option Response) :=
  b.send route a q [("csrf", (field page "csrf").getD "")]

/-- The whole flow on `store`, named `on`: two members sign in, one uploads a file and another
fetches it, a file over the policy's size is not listed, and after a restart its uploader
deletes the file. -/
def flow (on : String) (store : Db.Store ShelfDb ShelfError) (s3 : Testing.S3.Fake)
    (creds : SigV4.Credentials) (provider : Testing.OAuth.Fake) :
    Async (List (String × Bool)) := do
  let s : Settings := { settings with bucket := s3.bucket, creds }
  let signIn : OAuth.SignIn.Config :=
    { providers := [(provider.oidc "id", provider.client testOrigin "id")], key := noSignIn.key
      secure := false, http := { timeout_ms := 5000 } }
  let started ← OAuth.SignIn.start signIn
  let config : Config := { config with maxFiles := ⟨100, by decide⟩ }
  let start := App.start (writes config) (router config s signIn) store { port := 0 }
    (opts := ({ call := performCall { testSetup with bucket := s3.bucket, creds } started } :
      Http.RouterOptions ShelfCall ShelfReply))
  let server ← start
  let a ← Browser.new server.port testOrigin
  let b ← Browser.new server.port testOrigin
  let _ ← Testing.OAuth.signIn a provider "id" (googleUser "alice")
  let _ ← Testing.OAuth.signIn b provider "id" (googleUser "bob")
  let shelfPage ← a.get (Routes.home.path.print ())
  let uploadPage ← submit a shelfPage Routes.begin () ()
  let (action, fields) := (uploadOf uploadPage).getD ("", [])
  let posted ← Testing.S3.postForm action fields "twelve bytes".toUTF8
  let file := (fileOf uploadPage).getD ⟨-1⟩
  let listed ← submit a uploadPage Routes.uploaded file ()
  let seenByBob ← b.get (Routes.home.path.print ())
  let link := ((parse (text seenByBob)).bind (fileEntry · file)).bind (·.attr? "href")
  let fetched ← Testing.S3.follow (link.getD "") .get
  let big ← submit a shelfPage Routes.begin () ()
  let (bigAction, bigFields) := (uploadOf big).getD ("", [])
  let tooLarge ← Testing.S3.postForm bigAction bigFields (ByteArray.mk (Array.replicate 2048 0))
  let bigFile := (fileOf big).getD ⟨-1⟩
  let bigChecked ← submit a big Routes.uploaded bigFile ()
  let beforePrune ← a.get (Routes.home.path.print ())
  -- The prunes of `writes` as the server runs them at `now_ms` (`cutoff = now_ms - retention`).
  let pruneAt (now_ms : Nat) : Async Unit := do
    for p in (writes config).prunes do
      discard <| store.txn p.name (← Moment.read) (p.run (Int64.ofNat (now_ms - p.retention_ms)))
  let begun_ms ← Clock.wallMs
  -- Within the form's life and the grace after it: the upload may still reach the store.
  pruneAt (begun_ms + pendingRetention_ms config - 1000)
  let inGrace ← a.get (Routes.home.path.print ())
  -- Past them.
  pruneAt (begun_ms + pendingRetention_ms config + 1000)
  let afterPrune ← a.get (Routes.home.path.print ())
  server.stop
  let again ← start
  let a := a.at again.port
  let afterRestart ← a.get (Routes.home.path.print ())
  let deleted ← submit a afterRestart Routes.delete file ()
  let gone ← a.get (Routes.home.path.print ())
  again.stop
  return [
    (s!"shelf {on}: signed in by the provider, the store takes the file the form posts", status posted == 204),
    (s!"shelf {on}: the store holds it, so it is listed, and another member's link gets its bytes",
      status listed == 303 && lists seenByBob file && shows seenByBob "12 bytes"
        && (fetched.map (·.body) == some "twelve bytes".toUTF8)),
    (s!"shelf {on}: the store refuses a file over the policy's size, and so it is not listed",
      Testing.S3.code tooLarge == "EntityTooLarge" && status bigChecked == 409),
    (s!"shelf {on}: the pruner of `writes` keeps a pending upload through its form's life and the grace after it, then takes it off; the stored file stays",
      lists beforePrune bigFile && lists inGrace bigFile && listsNot afterPrune bigFile
        && lists afterPrune file),
    (s!"shelf {on}: the shelf is in the store: after a restart its uploader deletes the file",
      lists afterRestart file && hasForm afterRestart Routes.delete file && status deleted == 303
        && noForm gone Routes.delete file && listsNot gone file) ]

/-- The flow on the store in memory, and on PostgreSQL when `LANES_POSTGRES` names one, its
tables made by `migrations`. -/
def live : IO (List (String × Bool)) := do
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "shelf: the flow end to end" .openssl
  let creds : SigV4.Credentials := { accessKeyId := "AKIDTUTORIAL", secretAccessKey := ⟨"secret"⟩ }
  let s3 ← Testing.S3.Fake.start creds |>.block
  let provider ← Testing.OAuth.Fake.start |>.block
  try
    let rows ← Db.Memory.Database.new (migrations := migrations)
    let declared ← rows.declareSchema ShelfDb.schema
    let inMemory ← (flow "in memory" (rows.store ShelfDb ShelfError) s3 creds provider).block
    let onPostgres ← Postgres.Testing.withServer "shelf on postgres" fun pg => Lanes.block do
      let errors ← Postgres.Database.once pg
        (Postgres.reset ShelfDb.schema (migrations.map (·.name)) [{}])
      unless errors.isEmpty do return [(s!"shelf on postgres: the tables are dropped: {errors}", false)]
      let db ← Postgres.Database.open
        { pool := ← Postgres.Pool.new pg, migrations := Db.Migration.postgresFiles migrations
          source := some { sequence := {} } }
      try
        let problems ← db.prepareSchema ShelfDb.schema
        unless problems.isEmpty do
          return [(s!"shelf on postgres: the migrations make ShelfDb.schema: {problems}", false)]
        flow "on postgres" (db.store ShelfDb ShelfError) s3 creds provider
      finally db.close
    return (("shelf: the schema is declared on the store in memory", declared matches .ok ()) :: inMemory)
      ++ onPostgres
  finally
    Lanes.block s3.stop
    Lanes.block provider.stop

end Shelf.Tests

open Lanes.Testing Shelf.Tests in
def main (args : List String) : IO UInt32 := do
  let proofs ← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms", "Proofs.Checked"]
  let liveResults ← live
  report args <|
    [proofs] ++ Result.tests (loopback ++ setupTests ++ liveResults) ++ [modelCheck] ++
    Result.tests [("shelf: the model check catches a delete that takes off whoever asks", seededCaught)]
