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

/-- Whether the page `r` lists `file`; `false` when it is no page. -/
def lists {ρ : Type} [Body ρ] (r : ρ) (file : FileId) : Bool :=
  Testing.page r fun p => (fileEntry p file).isSome
/-- Whether the page `r` does not list `file`; `false` when it is no page. -/
def listsNot {ρ : Type} [Body ρ] (r : ρ) (file : FileId) : Bool :=
  Testing.page r fun p => (fileEntry p file).isNone

/-- What the upload page `r` posts the file to: the upload form's action and hidden fields. -/
def uploadOf {ρ : Type} [Body ρ] (r : ρ) : Option (String × List (String × String)) := do
  let f ← (← parse (text r)).byId uploadId
  let controls := (Node.elementsAll f.children).filter fun i =>
    (i.attr? "name").isSome && (i.attr? "disabled").isNone && i.attr? "type" != some "file"
  guard (controls.all fun i => i.tag == "input" && i.attr? "type" == some "hidden")
  return ((f.attr? "action").getD "", f.formData)

/-- Whether `r` sets the session's cookie to nothing that lasts: empty, and `Max-Age=0`. -/
def clearsSession (r : Response) : Bool :=
  Testing.setCookie (some r) settings.session.cookieName == some ""
    && r.headers.any fun (n, v) => n == "set-cookie" && v.startsWith (settings.session.cookieName ++ "=")
      && (Browser.Cookie.parse "shelf.test" false 0 v).any (·.2)

/-- Worker-only startup needs neither an origin nor an OAuth client. -/
def workerOnly : IO (List (String × Bool)) := do
  let cfg := Serve.app { testSetup with env := { testSetup.env with origin := none } }
  let result ← Testing.withApp cfg ["--worker-only", "--memory", "0"] fun port =>
    Http.Client.fetch port (Routes.home.request () ())
  match result with
  | .ok r => return [("shelf: the worker-only replica has no public page", r.status == 404)]
  | .error why => return [(why, false)]

open Http.Loopback (fetch peek) in
/-- Every route's answers in `Loopback`, with sealed session cookies and the store's answers
stubbed. -/
def loopback : IO (List (String × Bool)) :=
  return (shelf (some (.stored ⟨12, by decide⟩))).session do
    let signedOut ← fetch (Routes.home.request () ())
    let css ← fetch stylesheet.request
    let js ← fetch uploadScript.request
    let anonBegin ← fetch (Routes.begin.request () () [("origin", testOrigin)])
    let forged ← fetch (Routes.begin.formRequest () () [("csrf", "forged")] (as alice))
    let crossSite ← fetch (post Routes.begin () () alice "https://evil.example")
    let began ← fetch (post Routes.begin () () alice)
    let uploadPage ← fetch (Routes.upload.request file1 () (as alice))
    -- The upload was begun at the Loopback's clock: its form expires `upload_s` after.
    let expired ← peek fun lb =>
      (lb.send { Routes.upload.request file1 () (as alice) with
        arrived_ms := lb.now_ms + config.upload_s.val * 1000 }).2
    let notBobsUpload ← fetch (Routes.upload.request file1 () (as bob))
    let pendingPage ← fetch (Routes.home.request () () (as alice))
    let pendingToBob ← fetch (Routes.home.request () () (as bob))
    let full ← fetch (post Routes.begin () () bob)
    let unknown ← peek fun lb => ({ lb with outside := store none }.send (post Routes.uploaded file1 () alice)).2
    let missing ← peek fun lb => ({ lb with outside := store (some .missing) }.send (post Routes.uploaded file1 () alice)).2
    -- With no store to answer, an id bob has no upload under is refused before any `HEAD`.
    let notBegun ← peek fun lb => ({ lb with outside := store none }.send (post Routes.uploaded file1 () bob)).2
    let listed ← fetch (post Routes.uploaded file1 () alice)
    -- Calling `uploaded` again on an already-stored file refuses (409) without calling S3 `HEAD`
    -- and without overwriting the stored size.
    let listedAgain ← peek fun lb => ({ lb with outside := store none }.send (post Routes.uploaded file1 () alice)).2
    let storedUpload ← fetch (Routes.upload.request file1 () (as alice))
    let alicePage ← fetch (Routes.home.request () () (as alice))
    let bobPage ← fetch (Routes.home.request () () (as bob))
    let notTheirs ← fetch (post Routes.delete file1 () bob)
    let wrongMethod ← fetch { Routes.delete.request file1 () (as alice) with method := .get }
    let noId ← fetch { post Routes.delete file1 () alice with path := ["files", "one", "delete"] }
    let deleted ← fetch (post Routes.delete file1 () alice)
    -- Deleting a freshly-begun upload schedules its S3 DELETE job after form expiry + grace
    -- (`pendingRetention_ms`), not immediately, so a late S3 POST before expiry is still cleaned up.
    let queuedDelete ← peek fun lb =>
      match lb.db.deletes.get file1.val with
      | some r =>
        match ShelfDb.deletesQueue.decodeJobRow r with
        | some j =>
          j.key == deleteKey file1 && j.work == { file := file1 } && j.status == .pending
            && j.due_ms == deleteDueMs config (Int64.ofNat lb.now_ms) (Int64.ofNat lb.now_ms)
            && Int64.ofNat lb.now_ms < j.due_ms
        | none => false
      | none => false
    -- Deleting an upload after form expiry + grace schedules its S3 DELETE job immediately (`now_ms`).
    let expiredDeleteImmediate ← peek fun lb =>
      let (lb1, _) := lb.send (post Routes.begin () () alice)
      let later_ms := lb1.now_ms + pendingRetention_ms config + 1000
      let (lb2, _) := { lb1 with now_ms := later_ms }.send (post Routes.delete ⟨2⟩ () alice)
      match lb2.db.deletes.get 2 with
      | some r =>
        match ShelfDb.deletesQueue.decodeJobRow r with
        | some j => j.work == { file := ⟨2⟩ } && j.status == .pending && j.due_ms == Int64.ofNat later_ms
        | none => false
      | none => false
    let gone ← fetch (Routes.home.request () () (as alice))
    let signedOutAgain ← fetch (post Routes.signOut () () alice)
    -- A copied cookie of alice's is rejected immediately after sign-out; bob's session still works.
    let copiedHome ← fetch (Routes.home.request () () (as alice))
    let copiedBegin ← fetch (post Routes.begin () () alice)
    let bobStillIn ← fetch (Routes.home.request () () (as bob))
    return [
      ("shelf: only the personal home declares no-store, including the pending list",
        (signedOut.header? "cache-control").isNone &&
        [pendingPage, alicePage, bobPage].all fun r => headerValues r.headers "cache-control" == ["no-store"]),
      ("shelf: upload forms, expired forms and missing uploads forbid storage once",
        [uploadPage, expired, notBobsUpload, storedUpload].all fun r =>
          headerValues r.headers "cache-control" == ["no-store"] && (r.header? "etag").isNone),
      ("shelf: signed out, GET / links each provider's sign-in",
        signedOut.status == 200 && Testing.page signedOut fun p =>
          (p.elements "a").any (·.attr? "href" == some (Routes.signIn.link ⟨"id", by decide⟩))),
      ("shelf: every page loads the stylesheet, which is served",
        css.status == 200 && Testing.page signedOut fun p =>
          (p.elements "link").any (·.attr? "href" == some stylesheet.url)),
      ("shelf: every page loads the upload script, deferred, which is served",
        js.status == 200 && shows js "dataset.then" && Testing.page signedOut fun p =>
          (p.elements "script").any fun e => e.attr? "src" == some uploadScript.url && (e.attr? "defer").isSome),
      ("shelf: a write signed out is sent home (303)",
        anonBegin.status == 303 && anonBegin.header? "location" == some (Routes.home.link ())),
      ("shelf: a write with a forged token is refused (403), with a page that says so",
        forged.status == 403 && shows forged "Refused"),
      ("shelf: a write from another site is refused (403)", crossSite.status == 403),
      ("shelf: POST /files sends the member to the upload's page (303)",
        began.status == 303 && began.header? "location" == some (Routes.upload.link file1)),
      ("shelf: the upload's page has the form that posts the file to the store, under files/<id>",
        uploadPage.status == 200 && (uploadOf uploadPage).any (·.2.contains ("key", (objectKey file1).val))),
      ("shelf: the upload form names the status line and the form that lists the file, for upload.js",
        Testing.page uploadPage fun p => (p.byId uploadId).any fun f =>
          f.attr? "data-then" == some uploadedId.name && f.attr? "data-status" == some statusId.name),
      ("shelf: the upload's page has the form that lists the file",
        Testing.page uploadPage fun p =>
          (p.byId uploadedId).any fun f => f.submits == some (.post, Routes.uploaded.link file1)),
      ("shelf: another member's upload has no page for them (404)", notBobsUpload.status == 404),
      ("shelf: an upload whose form has expired has no form, and says to begin again (410)",
        expired.status == 410 && shows expired "begin the upload again"
          && (uploadOf expired).isNone),
      ("shelf: an upload begun is on its member's page, not yet uploaded",
        shows pendingPage "not uploaded yet"),
      ("shelf: an upload begun has its Delete button on its member's page",
        hasForm pendingPage Routes.delete file1),
      ("shelf: an upload begun is on no other member's page", listsNot pendingToBob file1),
      ("shelf: a full shelf takes no upload (409)", full.status == 409),
      ("shelf: when the store gives no answer, whether it holds the file is not known (504)",
        unknown.status == 504 && shows unknown "Not known"),
      ("shelf: a file the store does not hold is not listed (409)", missing.status == 409),
      ("shelf: an upload another member began is not theirs to list (409), with no call",
        notBegun.status == 409),
      ("shelf: a file the store holds is listed (303)", listed.status == 303),
      ("shelf: calling uploaded on an already-stored file is refused (409), with no call",
        listedAgain.status == 409),
      ("shelf: every member sees a listed file, with its size",
        lists bobPage file1 && shows bobPage "12 bytes"),
      ("shelf: a listed file has no upload page (404)", storedUpload.status == 404),
      ("shelf: its uploader's page has the file's Delete button", hasForm alicePage Routes.delete file1),
      ("shelf: another member's page has no Delete button for it", noForm bobPage Routes.delete file1),
      ("shelf: another member's delete is refused (403)", notTheirs.status == 403),
      ("shelf: GET on a POST route is 405", wrongMethod.status == 405),
      ("shelf: an id that is no number is 404", noId.status == 404),
      ("shelf: its uploader deletes it (303)", deleted.status == 303),
      ("shelf: deleting a freshly-begun file queues S3 delete after form expiry + grace", queuedDelete),
      ("shelf: deleting a file after form expiry + grace queues S3 delete immediately", expiredDeleteImmediate),
      ("shelf: a deleted file is gone from the page", noForm gone Routes.delete file1 && listsNot gone file1),
      ("shelf: signing out sends home (303)", signedOutAgain.status == 303),
      ("shelf: signing out clears the session's cookie", clearsSession signedOutAgain),
      ("shelf: after sign-out, a copied session cookie sees the signed-out page on GET /",
        copiedHome.status == 200 && noForm copiedHome Routes.begin ()),
      ("shelf: after sign-out, a copied session cookie is rejected on POST /files (303 to /)",
        copiedBegin.status == 303 && copiedBegin.header? "location" == some (Routes.home.link ())),
      ("shelf: signing out one member leaves another member's session open",
        bobStillIn.status == 200 && hasForm bobStillIn Routes.begin ()) ]

open Http.Loopback (fetch peek) in
/-- Per-member pending upload cap (`Config.pendingMax`) in `Loopback`: at and one past the cap,
isolation between members, and freeing slots via `seen`, `delete`, and `prunePending`. -/
def pendingCap : IO (List (String × Bool)) := do
  let capConfig : Config := { config with maxFiles := ⟨10, by decide⟩, pendingMax := ⟨2, by decide⟩ }
  let lb : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
    Loopback.ofSchema (router capConfig settings noSignIn) (cmdHandler capConfig).run
      (seededDb 1_700_000_000) (store (some (.stored ⟨12, by decide⟩)))
  return lb.session do
    let a1 ← fetch (post Routes.begin () () alice)
    let a2 ← fetch (post Routes.begin () () alice)
    let aOver ← fetch (post Routes.begin () () alice)
    let bobOk ← fetch (post Routes.begin () () bob)
    let listed1 ← fetch (post Routes.uploaded ⟨1⟩ () alice)
    let aAfterSeen ← fetch (post Routes.begin () () alice)
    let aOver2 ← fetch (post Routes.begin () () alice)
    let deleted2 ← fetch (post Routes.delete ⟨2⟩ () alice)
    let aAfterDel ← fetch (post Routes.begin () () alice)
    let aOver3 ← fetch (post Routes.begin () () alice)
    -- Prune all pending uploads begun before `now_ms + 1` via `prunePending`.
    let pruned ← peek fun s =>
      match (prunePending (Int64.ofNat (s.now_ms + 1))).run s.moment (fun _ => 0) 0 s.db with
      | .ok (n, db', _) => (n, db')
      | .error _ => (0, s.db)
    let aAfterPrune ← peek fun s =>
      ({ s with db := pruned.2 }.send (post Routes.begin () () alice)).2
    return [
      ("shelf pendingMax: member can begin up to pendingMax pending uploads (303)",
        a1.status == 303 && a2.status == 303),
      ("shelf pendingMax: one past pendingMax is refused (429)",
        aOver.status == 429 && shows aOver "Too many pending uploads"),
      ("shelf pendingMax: another member can still begin when the first is at pendingMax (303)",
        bobOk.status == 303),
      ("shelf pendingMax: completing via seen frees a pending slot (303)",
        listed1.status == 303 && aAfterSeen.status == 303 && aOver2.status == 429),
      ("shelf pendingMax: deleting a pending upload frees a pending slot (303)",
        deleted2.status == 303 && aAfterDel.status == 303 && aOver3.status == 429),
      ("shelf pendingMax: pruning expired pending uploads frees pending slots (303)",
        pruned.1 == 3 && aAfterPrune.status == 303) ]

/-! ## What `main` reads and builds -/

/-- A full environment `setup` reads, `extra` first so that it wins. -/
def vars (extra : Environment.Vars := []) : Environment.Vars :=
  extra ++ [ ("SHELF_SESSION_KEY", "shelf-test-session-key, thirty-two bytes or more"),
    ("SHELF_OAUTH_KEY", "shelf-test-oauth-key, thirty-two bytes or more of it"),
    ("S3_BUCKET", "shelf-test"), ("AWS_ACCESS_KEY_ID", "AKIDTEST"),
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

/-- An identity a provider verified, with `email`, of an account `hostedDomain` administers. -/
def identity (email : String) (verified : Bool := true) (hostedDomain : Option String := none) :
    OAuth.Identity :=
  { issuer := "https://issuer.test", subject := email, email := some email, emailVerified := verified
    hostedDomain }

/-- What `setup` reads, and who `admits` lets in. -/
def setupTests : IO (List (String × Bool)) :=
  return match Environment.read setup (vars [("SHELF_MAX_FILES", "7"), ("SHELF_MAX_PENDING", "3"),
      ("SHELF_MEMBERS", "Ann@Example.com, @Team.example")]) with
  | .error _ => [("shelf: setup reads its environment", false)]
  | .ok s =>
  [ ("shelf: the origin names the sign-in's redirects, the settings and the cookies' Secure",
      bootAt "http://127.0.0.1:9000" s && bootAt "https://shelf.example" s),
    ("shelf: SHELF_MAX_FILES is the one Config's", s.config.maxFiles.val == 7),
    ("shelf: a SHELF_MAX_FILES of 0 is refused",
      problems (vars [("SHELF_MAX_FILES", "0")])
        == [s!"SHELF_MAX_FILES=\"0\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]),
    ("shelf: a SHELF_MAX_FILES past the scan's limit is refused",
      problems (vars [("SHELF_MAX_FILES", toString (Db.Sql.Scan.limit_max + 1))])
        == [s!"SHELF_MAX_FILES=\"{Db.Sql.Scan.limit_max + 1}\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]),
    ("shelf: SHELF_MAX_PENDING is the one Config's", s.config.pendingMax.val == 3),
    ("shelf: SHELF_MAX_PENDING unset defaults to 10",
      (Environment.read setup (vars)).toOption.any (·.config.pendingMax.val == 10)),
    ("shelf: a SHELF_MAX_PENDING of 0 is refused",
      problems (vars [("SHELF_MAX_PENDING", "0")])
        == [s!"SHELF_MAX_PENDING=\"0\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]),
    ("shelf: a SHELF_MAX_PENDING past the scan's limit is refused",
      problems (vars [("SHELF_MAX_PENDING", toString (Db.Sql.Scan.limit_max + 1))])
        == [s!"SHELF_MAX_PENDING=\"{Db.Sql.Scan.limit_max + 1}\": not a whole number from 1 to {Db.Sql.Scan.limit_max}"]),
    ("shelf: SHELF_MEMBERS is read as addresses and domains, in lower case",
      s.config.members == [.address "ann@example.com", .domain "team.example"]),
    ("shelf: an entry of SHELF_MEMBERS that is no address or domain is refused",
      problems (vars [("SHELF_MEMBERS", "ann")])
        == ["SHELF_MEMBERS=\"ann\": not an email address, or @ and a domain"]),
    ("shelf: SHELF_MEMBERS unset is no member",
      (Environment.read setup (vars)).toOption.any (·.config.members.isEmpty)),
    ("shelf: a listed address is a member, in any case",
      admits s.config.members (identity "ANN@example.com")),
    ("shelf: another address at the listed address's domain is not",
      !admits s.config.members (identity "bob@example.com")),
    ("shelf: an address at a listed domain, of an account the domain administers, is a member",
      admits s.config.members (identity "eve@team.example" (hostedDomain := some "Team.example"))),
    ("shelf: an address at a listed domain of an account the domain does not administer is not",
      !admits s.config.members (identity "eve@team.example")),
    ("shelf: an address at a listed domain of an account another domain administers is not",
      !admits s.config.members (identity "eve@team.example" (hostedDomain := some "other.example"))),
    ("shelf: an address at a subdomain of a listed domain is not",
      !admits s.config.members (identity "eve@sub.team.example" (hostedDomain := some "team.example"))),
    ("shelf: an address the provider did not verify is not a member",
      !admits s.config.members (identity "ann@example.com" (verified := false))),
    ("shelf: S3_BUCKET and AWS_ACCESS_KEY_ID are required",
      problems ((vars).filter fun (n, _) => n != "S3_BUCKET" && n != "AWS_ACCESS_KEY_ID")
        == ["S3_BUCKET is not set", "AWS_ACCESS_KEY_ID is not set"]),
    ("shelf: a session key shorter than 32 bytes is refused without being shown",
      problems (vars [("SHELF_SESSION_KEY", "dev-session")])
        == ["SHELF_SESSION_KEY: shorter than 32 bytes (a secret, not shown)"]),
    ("shelf: a client id without its secret is refused, naming the secret",
      problems (vars [("GITHUB_CLIENT_ID", "id")]) == ["GITHUB_CLIENT_SECRET: set with GITHUB_CLIENT_ID, or neither"]),
    ("shelf: a client secret without its id is refused, naming the id",
      problems (vars [("GITHUB_CLIENT_SECRET", "secret")]) == ["GITHUB_CLIENT_ID: set with GITHUB_CLIENT_SECRET, or neither"]),
    ("shelf: with neither key set, each is named unset and no clash is said",
      problems ((vars).filter fun (n, _) => n != "SHELF_SESSION_KEY" && n != "SHELF_OAUTH_KEY")
        == ["SHELF_SESSION_KEY is not set", "SHELF_OAUTH_KEY is not set"]),
    ("shelf: an OAuth key the same as the session key is refused without either being shown",
      problems (vars [("SHELF_OAUTH_KEY", "shelf-test-session-key, thirty-two bytes or more")])
        == ["SHELF_OAUTH_KEY: the same as SHELF_SESSION_KEY: they must differ"]),
    ("shelf: the tests' members each have a session token", (session? alice).isSome && (session? bob).isSome),
    ("shelf: the migrations make ShelfDb.schema",
      migrationsDeclare migrations ShelfDb.schema) ]

/-! ## Served, against the fake OIDC provider and the fake S3 -/

/-- A user of the fake provider, `<subject>@example.com`, of an account `example.com` administers,
which the tests' `config` admits. -/
def googleUser (subject : String) : Testing.OAuth.User := { subject, hostedDomain := some "example.com" }

/-- The id an upload page's listing form names. -/
def fileOf (r : Option Response) : Option FileId := do
  let f ← (← parse (text r)).byId uploadedId
  let (file, _) ← Routes.uploaded.match? { method := .post, path := segments (← f.attr? "action") }
  return file

/-- The whole flow on `store`, named `on`: two members sign in and one who is not is refused, one
uploads a file and another fetches it, a file over the policy's size is not listed, and after a
restart its uploader deletes the file. Browsers follow the shelf's redirects, as a person's do. -/
def flow (on : String) (store : Db.Store ShelfDb ShelfError) (s3 : Testing.S3.Fake)
    (creds : SigV4.Credentials) (provider : Testing.OAuth.Fake) :
    Async (List (String × Bool)) := do
  let s : Settings := { settings with bucket := s3.bucket, creds }
  let signIn : OAuth.SignIn.Config :=
    { providers := [(provider.oidc "id", provider.client testOrigin "id")], key := noSignIn.key
      secure := false, http := { timeout_ms := 5000 } }
  let started ← OAuth.SignIn.start signIn
  let config : Config :=
    { config with
        maxFiles := ⟨100, by decide⟩
        pendingMax := ⟨1, by decide⟩
        upload_s := ⟨3, by decide⟩
        prune_grace_s := ⟨0, by decide⟩
        poll_ms := 50 }
  let liveSetup : Setup := { testSetup with config, bucket := s3.bucket, creds }
  let start := App.start (writes config) (router config s signIn) store { port := 0 }
    (opts := ({ call := performCall liveSetup started } :
      Http.RouterOptions ShelfCall ShelfReply))
    (workers := Serve.workers liveSetup)
  let server ← start
  let a ← Browser.new server.port testOrigin (redirects := 2)
  let b ← Browser.new server.port testOrigin (redirects := 2)
  let e ← Browser.new server.port testOrigin (redirects := 2)
  let _ ← Testing.OAuth.signIn a provider "id" (googleUser "alice")
  let _ ← Testing.OAuth.signIn b provider "id" (googleUser "bob")
  let outsider ← Testing.OAuth.signIn e provider "id"
    { subject := "eve", email := some "eve@elsewhere.example" }
  let outsiderSession ← e.cookie settings.session.cookieName
  -- A personal account that kept a verified address at the members' domain.
  let personal ← Browser.new server.port testOrigin (redirects := 2)
  let kept ← Testing.OAuth.signIn personal provider "id" { subject := "carol" }
  let keptSession ← personal.cookie settings.session.cookieName
  let shelfPage ← a.send Routes.home () ()
  let forgedForm ← a.submit shelfPage Routes.begin () () [("csrf", "forged")]
  let uploadPage ← a.submit shelfPage Routes.begin () ()
  let some file := fileOf uploadPage
    | return [(s!"shelf {on}: POST /files leads to the upload's page", false)]
  let (action, fields) := (uploadOf uploadPage).getD ("", [])
  let posted ← Testing.S3.postForm action fields "twelve bytes".toUTF8
  let listed ← a.submit uploadPage Routes.uploaded file ()
  let listedAgain ← a.submit uploadPage Routes.uploaded file ()
  let seenByBob ← b.send Routes.home () ()
  let link := ((parse (text seenByBob)).bind (fileEntry · file)).bind (·.attr? "href")
  let fetched ← Testing.S3.follow (link.getD "") .get
  -- The clock before the big upload is begun, so `begun_ms` is at or after it.
  let beforeBig_ms ← Clock.wallMs
  let big ← a.submit shelfPage Routes.begin () ()
  let some bigFile := fileOf big
    | return [(s!"shelf {on}: a second POST /files leads to its upload's page", false)]
  let (bigAction, bigFields) := (uploadOf big).getD ("", [])
  let tooLarge ← Testing.S3.postForm bigAction bigFields (ByteArray.mk (Array.replicate 2048 0))
  let bigChecked ← a.submit big Routes.uploaded bigFile ()
  -- With `pendingMax = 1` and `bigFile` still pending, alice is capped (429) while bob can begin.
  let aliceCapped ← a.submit shelfPage Routes.begin () ()
  let bobBegins ← b.submit seenByBob Routes.begin () ()
  let beforePrune ← a.send Routes.home () ()
  -- The prunes of `writes` as the server runs them at `now_ms` (`cutoff = now_ms - retention`).
  let pruneAt (now_ms : Nat) : Async Unit := do
    for p in (writes config).prunes do
      discard <| store.txn p.name (← Moment.read) (p.run (Int64.ofNat (now_ms - p.retention_ms)))
  -- Within the form's life and the grace after it: the cutoff is before the upload was begun.
  pruneAt (beforeBig_ms + pendingRetention_ms config - 1000)
  let inGrace ← a.send Routes.home () ()
  -- Past them: the cutoff is after it was begun.
  pruneAt ((← Clock.wallMs) + pendingRetention_ms config + 1000)
  let afterPrune ← a.send Routes.home () ()
  -- Once pruned, alice's pending slot is free again.
  let aliceAfterPrune ← a.submit afterPrune Routes.begin () ()
  server.stop
  let again ← start
  let a := a.at again.port
  let afterRestart ← a.send Routes.home () ()
  let gone ← a.submit afterRestart Routes.delete file ()
  -- Wait for the upload form's expiry + grace (`deleteDueMs`) and for the outbox delete worker
  -- to execute S3 DELETE on `files/<id>`.
  let mut objectGone := false
  for _ in [0:100] do
    if (← S3.exchange s3.bucket creds (.head (objectKey file))) == some .missing then
      objectGone := true
      break
    sleep (.ofNat 50)
  let afterDeleteFetch ← Testing.S3.follow (link.getD "") .get
  -- Copy alice's session cookie into another browser before she signs out.
  let copiedVal ← a.cookie settings.session.cookieName
  let copied ← Browser.new again.port testOrigin (redirects := 0)
  if let some v := copiedVal then
    copied.keep { name := settings.session.cookieName, value := v }
  let copiedBefore ← copied.send Routes.home () ()
  -- Sign alice out: her session row is deleted in the database.
  let _ ← a.submit gone Routes.signOut () ()
  -- The copied cookie must be rejected immediately on the very next request.
  let copiedAfterHome ← copied.send Routes.home () ()
  let copiedAfterBegin ← copied.submit copiedBefore Routes.begin () ()
  again.stop
  return [
    (s!"shelf {on}: an identity that is no member is refused (403)", status outsider == 403),
    (s!"shelf {on}: an identity that is no member gets no session's cookie", outsiderSession.isNone),
    (s!"shelf {on}: a verified address at the members' domain, of an account the domain does not administer, is refused (403)",
      status kept == 403 && keptSession.isNone),
    (s!"shelf {on}: the page's own form with a forged token is refused (403)", status forgedForm == 403),
    (s!"shelf {on}: a member signed in by the provider gets the upload's page", status uploadPage == 200),
    (s!"shelf {on}: the store takes the file the form posts", status posted == 204),
    (s!"shelf {on}: the store holds it, so it is listed", lists listed file && shows listed "12 bytes"),
    (s!"shelf {on}: calling uploaded again on a stored file is refused (409)", status listedAgain == 409),
    (s!"shelf {on}: another member sees it", lists seenByBob file),
    (s!"shelf {on}: another member's link gets its bytes", fetched.map (·.body) == some "twelve bytes".toUTF8),
    (s!"shelf {on}: the store refuses a file over the policy's size", Testing.S3.code tooLarge == "EntityTooLarge"),
    (s!"shelf {on}: a file the store refused is not listed (409)", status bigChecked == 409),
    (s!"shelf {on}: a member at pendingMax is refused another upload (429)", status aliceCapped == 429),
    (s!"shelf {on}: another member can still begin an upload when the first is at pendingMax", status bobBegins == 200),
    (s!"shelf {on}: a pending upload is on its member's page", lists beforePrune bigFile),
    (s!"shelf {on}: the pruner of `writes` keeps a pending upload through its form's life and the grace after it",
      lists inGrace bigFile),
    (s!"shelf {on}: the pruner of `writes` takes a pending upload off past them", listsNot afterPrune bigFile),
    (s!"shelf {on}: the pruner of `writes` keeps a stored file", lists afterPrune file),
    (s!"shelf {on}: after pruning, the member can begin an upload again", status aliceAfterPrune == 200),
    (s!"shelf {on}: the shelf is in the store: after a restart its uploader's page has the file's Delete button",
      hasForm afterRestart Routes.delete file),
    (s!"shelf {on}: its uploader deletes the file, and it is gone",
      status gone == 200 && noForm gone Routes.delete file && listsNot gone file),
    (s!"shelf {on}: the delete worker removes the object from S3",
      objectGone && status afterDeleteFetch == 404),
    (s!"shelf {on}: before sign-out, a copied session cookie accesses the shelf",
      status copiedBefore == 200 && hasForm copiedBefore Routes.begin ()),
    (s!"shelf {on}: after sign-out, the copied session cookie sees the signed-out page on GET /",
      status copiedAfterHome == 200 && noForm copiedAfterHome Routes.begin ()),
    (s!"shelf {on}: after sign-out, the copied session cookie is rejected on POST /files (303 to /)",
      status copiedAfterBegin == 303 &&
        (copiedAfterBegin.bind (·.header? "location")) == some (Routes.home.link ())) ]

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
    let onPostgres ← Postgres.Testing.withReset "shelf on postgres" ShelfDb.schema migrations
        fun pg => Lanes.block do
      let db ← Postgres.Database.open
        { pool := ← Postgres.Pool.new pg { max := Postgres.fitMax 10 1 (← Lanes.Http.Cores.count {}) }, migrations := Db.Migration.postgresFiles migrations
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
/-- The proofs built, then the tests, then the model checks (D7), each when its turn comes. -/
def main (args : List String) : IO UInt32 :=
  Lanes.Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms", "Proofs.Checked"],
      .tests [loopback, pendingCap, setupTests, workerOnly, live],
      .checks [modelCheck, bucketDeleteCheck, signOutCheck],
      .tests [seededCaught] ]
