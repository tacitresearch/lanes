import Lanes
import Lanes.Testing
import Site.Serve

/-!
`lake test`: the proofs and their axiom gate built, the router in `Loopback.ofUnit` (pages, the
stylesheet, the theme cookie and CSRF), the site served by `App.run` with no store
(`Db.Choice.none`, no arguments), and `--export`.
-/

open Lanes Site
open Lanes.Testing (text shows page)

/-- The origin the tests' router is configured with and their requests come from. -/
def testOrigin : String := "http://127.0.0.1"

/-- The key the tests seal preference cookies under. -/
def testKey : Hmac.Key := Hmac.Key.of "site-test-cookie-key-32-bytes!!!".toUTF8

/-- The router's settings in the tests: over plain HTTP, so the cookie has no `__Host-`. -/
def settings : Web.Settings := { keys := .of testKey, origin := testOrigin }

/-- The `cookie` header that sends back the preference cookie `r` set, if it set one. -/
def prefsCookie (r : Http.Response) : Option (String × String) :=
  (Testing.setCookie (some r) (Web.prefsCookieName false)).map fun token =>
    ("cookie", s!"{Web.prefsCookieName false}={token}")

/-- `token` with its last character changed: a cookie the site did not seal. -/
def tampered (token : String) : String :=
  (token.dropEnd 1).toString ++ (if token.back == 'A' then "B" else "A")

/-- Whether the page `r` is in `theme`. -/
def inTheme {α : Type} [Testing.Body α] (r : α) (theme : Web.Theme) : Bool :=
  page r fun p => (p.elements "body").any (·.attr? "data-theme" == some theme.name)

/-- The post the tests read, and a slug no post has. -/
def lorem : Http.Slug := ⟨"lorem-ipsum", by decide⟩
def nowhere : Http.Slug := ⟨"nowhere", by decide⟩

/-- `POST /theme` from `origin`, its form returning to `back`. -/
def postTheme (origin : String) (back : String := Web.Here.home.link)
    (headers : List (String × String) := []) : Http.Request :=
  Web.Routes.theme.formRequest () () [("back", back)] (("origin", origin) :: headers)

open Http.Loopback (fetch peek) in
def loopbackTests : List (String × Bool) :=
  (Http.Loopback.ofUnit (Web.router settings)).session do
    let homeLight ← fetch (Web.Routes.home.request () ())
    let about ← fetch (Web.Routes.about.request () ())
    let post ← fetch (Web.Routes.post.request lorem ())
    let noPost ← fetch (Web.Routes.post.request nowhere ())
    let css200 ← fetch Web.stylesheet.request
    let etag := (css200.header? "etag").getD ""
    let css304 ← fetch (Web.stylesheet.request [("if-none-match", etag)])
    let crossPost ← fetch (postTheme "https://evil.example")
    let offSite ← peek fun lb => (lb.send (postTheme testOrigin "//evil.example/x")).2
    let toggled ← fetch (postTheme testOrigin (Web.Here.post lorem).link)
    let homeDark ← fetch (Web.Routes.home.request () () (prefsCookie toggled).toList)
    let homeTampered ← fetch (Web.Routes.home.request () ()
      ((prefsCookie toggled).map fun (h, v) => (h, tampered v)).toList)
    return [ ("site loopback: GET / lists the posts in the light theme with security headers; GET /about answers",
        homeLight.status == 200 && inTheme homeLight .light
          && page homeLight (·.elements "a" |>.any (·.attr? "href" == some (Web.Routes.post.link lorem)))
          && homeLight.header? "x-content-type-options" == some "nosniff"
          && about.status == 200 && shows (text about) "About"),
      ("site loopback: GET /posts/<slug> renders the post, and an unknown slug answers 404",
        post.status == 200 && shows (text post) "Lorem ipsum dolor sit amet"
          && shows (text post) "Duis aute irure" && noPost.status == 404),
      ("site loopback: static style.css serves ETag and answers 304 on If-None-Match",
        css200.status == 200 && !etag.isEmpty && shows (text css200) "data-theme=\"dark\""
          && css304.status == 304 && css304.body.isEmpty),
      ("site loopback: cross-origin POST /theme is refused with 403",
        crossPost.status == 403),
      ("site loopback: POST /theme seals the other theme in a cookie and returns to the page its form is on",
        toggled.status == 303 && toggled.header? "location" == some "/posts/lorem-ipsum"
          && (prefsCookie toggled).isSome
          && homeDark.status == 200 && inTheme homeDark .dark),
      ("site loopback: a form whose return is off the site returns home",
        offSite.status == 303 && offSite.header? "location" == some "/"),
      ("site loopback: a cookie the site did not seal falls back to the light theme",
        homeTampered.status == 200 && inTheme homeTampered .light),
      ("site loopback: a theme whose cookie would pass Auth.box_max bytes, under a key id of 4000 digits, is refused 500 with no cookie",
        let long : Web.Settings := { settings with keys := { current := ⟨10 ^ 4000, testKey⟩ } }
        let (_, refused) := (Http.Loopback.ofUnit (Web.router long)).send (postTheme testOrigin)
        refused.status == 500 && (refused.header? "set-cookie").isNone),
      ("site loopback: over HTTPS the preference cookie is a Secure __Host- cookie",
        let https : Web.Settings := { settings with origin := "https://site.example" }
        let (_, r) := (Http.Loopback.ofUnit (Web.router https)).send (postTheme "https://site.example")
        r.status == 303 && (Testing.setCookie (some r) "__Host-site_prefs").isSome
          && ((r.header? "set-cookie").getD "").contains "Secure") ]

/-- `App.run` serves the site with no `--memory` and no `DATABASE_URL`, and no arguments. -/
def liveTests : IO (List (String × Bool)) := do
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
      database := none, liveKey := none, uses := .server }
  let app := Serve.app { env, cookieKey := some testKey } testKey
  let served ← IO.mkRef none
  let exit ← App.run
    { app with
      server := { app.server with port := 0, cores := 1, poll_ms := 20 }
      waitForStop := some fun srv => do
        try
          let home0 ← Http.Client.fetch srv.port (Web.Routes.home.request () ())
          let themed ← Http.Client.fetch srv.port (postTheme testOrigin)
          let home1 ← Http.Client.fetch srv.port (Web.Routes.home.request () () (prefsCookie themed).toList)
          let css ← Http.Client.fetch srv.port Web.stylesheet.request
          let ready ← Http.Client.fetch srv.port { method := .get, path := ["readyz"] }
          served.set (some (home0.status == 200 && inTheme home0 .light
            && themed.status == 303 && home1.status == 200 && inTheme home1 .dark
            && css.status == 200 && ready.status == 200))
        finally Lanes.block srv.stop } []
  let servedOk ← served.get
  return [("site live: App.run starts on Db.Choice.none with no arguments, and its theme cookie works",
    exit == 0 && servedOk == some true)]

/-- `--export` writes each file of `Web.exportTargets` into a new directory, with the bytes
`exportRouter` serves at its path, and refuses a directory that is not empty. -/
def exportTests : IO (List (String × Bool)) := do
  let tmpDir ← IO.FS.createTempDir
  let outDir := tmpDir / "dist"
  let lb := Http.Loopback.ofUnit Web.exportRouter
  let server := Http.Loopback.ofUnit (Web.router settings)
  try
    let code ← Serve.exportToDir outDir
    let written ← Web.exportTargets.mapM fun t => do
      let onDisk := t.file.foldl (· / ·) outDir
      let bytes ← if ← onDisk.pathExists then IO.FS.readBinFile onDisk else pure ByteArray.empty
      return (t, bytes)
    let files ← (← outDir.walkDir).filterM fun p => return !(← p.isDir)
    -- A second export into the same directory is refused, so no removed page lingers there.
    let again ← Serve.exportToDir outDir
    -- Each page on disk is the server's page but for the theme form and the footer: the same
    -- title, navigation, theme and content, read from both as parsed pages.
    let pagesAlike := Web.Here.all.all fun here =>
      let path := (here.link.splitOn "/").filter (· != "")
      let file := ((written.find? (·.1.path == path)).bind (String.fromUTF8? ·.2)).getD ""
      let served := text (server.send { method := .get, path }).2
      let shared (p : Testing.Html.Page) : List String :=
        ["title", "nav", "main"].flatMap (fun tag => (p.elements tag).map reprStr)
          ++ (p.elements "body").map (·.attr? "data-theme" |>.getD "")
      let fileShared := (Testing.Html.parse file).map shared
      fileShared.isSome && fileShared == (Testing.Html.parse served).map shared
        && page served (·.formFor? Web.Routes.theme () |>.isSome)
        && page file (·.elements "form" |>.isEmpty)
        && page file (·.elements "footer" |>.any (shows ·.text "Written to disk"))
    return [
      ("site export: --export writes each target, its bytes what exportRouter serves at its path with the status it should",
        code == 0 && files.size == Web.exportTargets.length
          && written.all fun (t, bytes) =>
            let resp := (lb.send { method := .get, path := t.path }).2
            resp.status == t.status && !bytes.isEmpty && bytes == resp.body),
      ("site export: each page written is the server's page without its theme form",
        code == 0 && pagesAlike),
      ("site export: --export refuses a directory that is not empty", code == 0 && again == 1) ]
  finally
    IO.FS.removeDirAll tmpDir

def main (args : List String) : IO UInt32 := do
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
      ++ Testing.Result.tests (loopbackTests ++ (← liveTests) ++ (← exportTests)))
