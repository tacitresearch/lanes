import Lanes
import Lanes.Testing
import Site.Serve

/-! `lake test`: proof & axiom gate, `Loopback.ofUnit` cookie/static/CSRF tests, live store-less `App.run` (`Db.Choice.none` with `[]` args), and `--export` static export tests. -/

open Lanes Site
open Lanes.Testing (text shows page)

def testOrigin : String := "http://127.0.0.1"

def testKeys : Auth.Keys :=
  Auth.Keys.of (Hmac.Key.of "site-test-cookie-key-32-bytes!!!".toUTF8)

/-- A page the server serves as a static host shows it: without the theme form, which posts to
the server, and with the export's footer. Everything else is the same byte for byte. -/
def asExported (page : String) : String :=
  let page := match page.splitOn "<form" with
    | [before, rest] => before ++ "</form>".intercalate ((rest.splitOn "</form>").drop 1)
    | _ => page
  page.replace "Served by Lanes with no database." "Written to disk by Lanes."

def cookiePair (r : Http.Response) : String :=
  (((r.header? "set-cookie").getD "").splitOn ";").headD ""

/-- The post the tests read, and a slug no post has. -/
def lorem : Http.Slug := ⟨"lorem-ipsum", by decide⟩
def nowhere : Http.Slug := ⟨"nowhere", by decide⟩

/-- Whether the page `r` is in `theme`. -/
def inTheme {α : Type} [Testing.Body α] (r : α) (theme : Web.Theme) : Bool :=
  page r fun p => (p.elements "body").any (·.attr? "data-theme" == some theme.name)

/-- `POST /theme` from `origin`, with `headers`. -/
def postTheme (origin : String) (headers : List (String × String) := []) : Http.Request :=
  Web.Routes.theme.request () () (("origin", origin) :: headers)

open Http.Loopback (fetch peek) in
def loopbackTests : List (String × Bool) :=
  (Http.Loopback.ofUnit (Web.router testKeys testOrigin)).session do
    let homeLight ← fetch (Web.Routes.home.request () ())
    let about ← fetch (Web.Routes.about.request () ())
    let post ← fetch (Web.Routes.post.request lorem ())
    let noPost ← fetch (Web.Routes.post.request nowhere ())
    let css200 ← fetch Web.stylesheet.request
    let etag := (css200.header? "etag").getD ""
    let css304 ← fetch (Web.stylesheet.request [("if-none-match", etag)])
    let crossPost ← fetch (postTheme "https://evil.example")
    let toggledElsewhere ← peek fun lb =>
      (lb.send (postTheme testOrigin [("referer", testOrigin ++ ".evil.example/x")])).2
    let toggled ← fetch
      (postTheme testOrigin [("referer", testOrigin ++ Web.Routes.post.link lorem)])
    let savedCookie := cookiePair toggled
    let homeDark ← fetch (Web.Routes.home.request () () [("cookie", savedCookie)])
    let homeTampered ← fetch
      (Web.Routes.home.request () () [("cookie", "site_prefs=v2.0.9999999999.tampered")])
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
      ("site loopback: same-origin POST /theme sets AEAD v2 cookie, returns to the page it came from, and GET / reflects dark theme",
        toggled.status == 303 && toggled.header? "location" == some "/posts/lorem-ipsum"
          && toggledElsewhere.header? "location" == some "/" && savedCookie.startsWith "site_prefs=v2."
          && homeDark.status == 200 && inTheme homeDark .dark),
      ("site loopback: tampered cookie falls back cleanly to default light theme",
        homeTampered.status == 200 && inTheme homeTampered .light),
      ("site loopback: a theme whose cookie would pass Auth.box_max bytes, under a key id of 4000 digits, is refused 500 with no cookie",
        let longKeys : Auth.Keys := { current := ⟨10 ^ 4000, testKeys.current.key⟩ }
        let (_, refused) := (Http.Loopback.ofUnit (Web.router longKeys testOrigin)).send
          (postTheme testOrigin)
        refused.status == 500 && (refused.header? "set-cookie").isNone) ]

def liveAndExportTests : IO (List (String × Bool)) := do
  -- Live `App.run` on ephemeral port 0 with `[]` args: NO `--memory` and NO `DATABASE_URL`.
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
      database := none, liveKey := none, uses := .server }
  let liveOkRef ← IO.mkRef false
  let baseCfg := Serve.appConfig testKeys (some env)
  let liveExit ← App.run
    { baseCfg with
      server := { baseCfg.server with port := 0, cores := 1, poll_ms := 20 }
      waitForStop := some fun srv => do
        let home0 ← Http.Client.fetch srv.port (Web.Routes.home.request () ())
        let themed ← Http.Client.fetch srv.port (postTheme testOrigin)
        let c := cookiePair themed
        let home1 ← Http.Client.fetch srv.port (Web.Routes.home.request () () [("cookie", c)])
        let css ← Http.Client.fetch srv.port Web.stylesheet.request
        let ready ← Http.Client.fetch srv.port { method := .get, path := ["readyz"] }
        liveOkRef.set (home0.status == 200 && inTheme home0 .light
          && themed.status == 303 && home1.status == 200 && inTheme home1 .dark
          && css.status == 200 && ready.status == 200)
        Lanes.block srv.stop } []
  let liveOk ← liveOkRef.get
  -- Static export: each file on disk is what `exportRouter` serves at the page's path, and each
  -- page is the server's, as `asExported` takes it to a static host.
  let tmpDir ← IO.FS.createTempDir
  let outDir := tmpDir / "dist"
  let lb := Http.Loopback.ofUnit Web.exportRouter
  let server := Http.Loopback.ofUnit (Web.router testKeys testOrigin)
  let pages : List (List String) := [[], ["about"]] ++ Web.posts.map (["posts", ·.slug.text])
  -- Each file, the path it is served at, the status there, and whether it is a page.
  let targets := pages.map (fun p => (p ++ ["index.html"], p, 200, true))
    ++ [(["style.css"], ["style.css"], 200, false),
        (["404.html"], ["posts", "not-found"], 404, true)]
  let (exportExit, again, parity, exportedOk) ← try
    let code ← Serve.exportToDir outDir
    let mut parity := true
    let mut written : List (List String × String) := []
    for (file, path, status, page) in targets do
      let onDisk := file.foldl (· / ·) outDir
      let bytes ← if ← onDisk.pathExists then IO.FS.readBinFile onDisk else pure ByteArray.empty
      let resp := (lb.send { method := .get, path }).2
      let served := (server.send { method := .get, path }).2
      let body := (String.fromUTF8? bytes).getD ""
      parity := parity && resp.status == status && !bytes.isEmpty && bytes == resp.body
        && served.status == status
        && (if page then body == asExported (text served) && body != text served
            else bytes == served.body)
      written := written ++ [(file, body)]
    let shown := fun (file : List String) (needle : String) =>
      shows ((written.lookup file).getD "") needle
    let read := fun (file : List String) (holds : Testing.Html.Page → Bool) =>
      page ((written.lookup file).getD "") holds
    let files ← (← outDir.walkDir).filterM fun p => return !(← p.isDir)
    -- A second export into the same directory is refused, so no removed page lingers there.
    let again ← Serve.exportToDir outDir
    pure (code, again, parity,
      files.size == targets.length
        && shown ["index.html"] "Sed ut perspiciatis"
        && read ["index.html"] (·.formFor? Web.Routes.theme () |>.isNone)
        && shown ["about", "index.html"] "About"
        && shown ["posts", "lorem-ipsum", "index.html"] "Duis aute irure"
        && shown ["404.html"] "No post lives at this address"
        && read ["404.html"] (·.elements "form" |>.isEmpty)
        && shown ["style.css"] "data-theme=\"dark\"")
  finally
    IO.FS.removeDirAll tmpDir
  return [
    ("site live: App.run starts on Db.Choice.none with [] args (no --memory, no DATABASE_URL)",
      liveExit == 0 && liveOk),
    ("site export: --export writes the index, each post, the stylesheet and 404.html to disk, with no theme form",
      exportExit == 0 && exportedOk),
    ("site export: --export refuses a directory that is not empty",
      exportExit == 0 && again == 1),
    ("site export: each exported file's bytes are what exportRouter serves at its path, and each page is the server's without its theme form",
      exportExit == 0 && parity) ]

def main (args : List String) : IO UInt32 := do
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
      ++ Testing.Result.tests (loopbackTests ++ (← liveAndExportTests)))
