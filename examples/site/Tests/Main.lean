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

/-- The preference cookie `r` set, if it set one. -/
def prefsToken (r : Http.Response) : Option String :=
  Testing.setCookie (some r) (settings.prefs.cookieName)

/-- The `cookie` header that sends `token` back as the preference cookie. -/
def prefsHeader (token : String) : String × String :=
  ("cookie", Http.cookieHeader [(settings.prefs.cookieName, token)])

/-- The `cookie` header that sends back the preference cookie `r` set, if it set one. -/
def sendBack (r : Http.Response) : List (String × String) :=
  (prefsToken r).map prefsHeader |>.toList

/-- `token` with its last character changed: a cookie the site did not seal. -/
def tampered (token : String) : String :=
  (token.dropEnd 1).toString ++ (if token.back == 'A' then "B" else "A")

/-- Whether the page `r` is in `theme`. -/
def inTheme {α : Type} [Testing.Body α] (r : α) (theme : Web.Theme) : Bool :=
  page r fun p => (p.elements "body").any (·.attr? "data-theme" == some theme.name)

/-- The post the tests read. -/
def lorem : Http.Slug := ⟨"lorem-ipsum", by decide⟩

/-- A slug no post has. -/
def nowhere : Http.Slug := ⟨"nowhere", by decide⟩

/-- The `GET` of the page, by its route. -/
def pageRequest : Web.Here → Http.Request
  | .home => Web.Routes.home.request () ()
  | .about => Web.Routes.about.request () ()
  | .post slug => Web.Routes.post.request slug ()

/-- `POST /theme` from `origin`, its form returning to `back`. -/
def postTheme (origin : String) (back : String := Web.Here.home.link)
    (headers : List (String × String) := []) : Http.Request :=
  Web.Routes.theme.formRequest () () [("back", back)] (("origin", origin) :: headers)

/-- What a theme switched under `s` from `origin` answers, in a router of its own. -/
def themeUnder (s : Web.Settings) (origin : String) : Http.Response :=
  ((Http.Loopback.ofUnit (Web.router s)).send (postTheme origin)).2

open Http.Loopback (fetch peek) in
/-- The router in `Loopback`: the pages, the stylesheet and its cache check, the theme form from
another origin and from the site's, the cookie it sets read back, sent tampered with, and set
over HTTPS, and a cookie too long to set. -/
def loopbackTests : IO (List (String × Bool)) :=
  return (Http.Loopback.ofUnit (Web.router settings)).session do
    let home ← fetch (pageRequest .home)
    let about ← fetch (pageRequest .about)
    let post ← fetch (pageRequest (.post lorem))
    let noPost ← fetch (pageRequest (.post nowhere))
    let css200 ← fetch Web.stylesheet.request
    let some etag := css200.header? "etag"
      | return [("site loopback: GET /style.css sends an ETag", false)]
    let css304 ← fetch (Web.stylesheet.request [("if-none-match", etag)])
    -- The pages are cached as `Web.pageFreshness` says: a matching ETag is answered `304`, a
    -- cookie makes the page private, and the theme's answer, which sets one, is never stored.
    let homeTag := Http.Static.etagOf home.body
    let home304 ← fetch (Web.Routes.home.request () () [("if-none-match", homeTag)])
    let homeOtherTag ← fetch (Web.Routes.home.request () () [("if-none-match", "\"other\"")])
    let crossPost ← fetch (postTheme "https://evil.example")
    let offSite ← peek fun lb => (lb.send (postTheme testOrigin "//evil.example/x")).2
    -- `back` is a link the site printed, which has no trailing `/` and no query.
    let trailing ← peek fun lb => (lb.send (postTheme testOrigin "/about/")).2
    let withQuery ← peek fun lb => (lb.send (postTheme testOrigin "/posts/lorem-ipsum?y=1")).2
    let toggled ← fetch (postTheme testOrigin (Web.Here.post lorem).link)
    let homeDark ← fetch (Web.Routes.home.request () () (sendBack toggled))
    let homeTampered ← fetch (Web.Routes.home.request () ()
      ((prefsToken toggled).map (prefsHeader ∘ tampered) |>.toList))
    -- A key id of 4000 digits makes every token longer than `Auth.box_max`.
    let tooLong := themeUnder { settings with keys := { current := ⟨10 ^ 4000, testKey⟩ } } testOrigin
    let https := themeUnder { settings with origin := "https://site.example" } "https://site.example"
    let httpsCookie := (https.header? "set-cookie").bind
      (Testing.Browser.Cookie.parse "site.example" true 0 ·)
    return [
      ("site loopback: GET / answers 200", home.status == 200),
      ("site loopback: GET / with no cookie is in the light theme", inTheme home .light),
      ("site loopback: GET / links each post",
        Web.posts.all fun p =>
          page home (·.elements "a" |>.any (·.attr? "href" == some (Web.Routes.post.link p.slug)))),
      ("site loopback: GET / sends the router's security headers",
        home.header? "x-content-type-options" == some "nosniff"),
      ("site loopback: GET / with no cookie may be kept by any cache, for a minute and a CDN's ten",
        home.header? "cache-control" == some Web.pageFreshness.render
          && Web.pageFreshness.render == "public, max-age=60, s-maxage=600"
          && home.header? "vary" == some "Cookie, Authorization"
          && home.header? "etag" == some homeTag),
      ("site loopback: GET / with its ETag in If-None-Match answers 304 with no body and the same ETag",
        home304.status == 304 && home304.body.isEmpty && home304.header? "etag" == some homeTag
          && home304.header? "cache-control" == home.header? "cache-control"),
      ("site loopback: GET / with another ETag in If-None-Match answers the full page",
        homeOtherTag.status == 200 && homeOtherTag.body == home.body),
      ("site loopback: GET / with the theme cookie is private to the browser",
        homeDark.header? "cache-control" == some "private, max-age=60"
          && homeDark.header? "vary" == some "Cookie, Authorization" && (homeDark.header? "etag").isSome),
      ("site loopback: POST /theme, which sets the cookie, is never stored and has no ETag",
        toggled.header? "cache-control" == some "no-store" && (toggled.header? "etag").isNone),
      ("site loopback: GET /posts/<slug> of a slug no post has (404) is never stored",
        noPost.header? "cache-control" == some "no-store"),
      ("site loopback: GET /about answers the about page",
        about.status == 200 && page about (·.elements "h1" |>.any (·.text == "About"))),
      ("site loopback: GET /posts/<slug> answers the post's paragraphs",
        post.status == 200 && shows (text post) "Duis aute irure"),
      ("site loopback: GET /posts/<slug> of a slug no post has answers 404", noPost.status == 404),
      ("site loopback: GET /style.css answers the stylesheet",
        css200.status == 200 && shows (text css200) "data-theme=\"dark\""),
      ("site loopback: GET /style.css with its ETag in If-None-Match answers 304 with no body",
        css304.status == 304 && css304.body.isEmpty),
      ("site loopback: POST /theme from another origin is refused with 403", crossPost.status == 403),
      ("site loopback: POST /theme answers 303 to the page its form is on",
        toggled.status == 303 && toggled.header? "location" == some (Web.Routes.post.link lorem)),
      ("site loopback: GET / with the cookie POST /theme set is in the dark theme",
        homeDark.status == 200 && inTheme homeDark .dark),
      ("site loopback: POST /theme whose form returns off the site returns home",
        offSite.status == 303 && offSite.header? "location" == some (Web.Routes.home.link ())),
      ("site loopback: POST /theme whose form returns to a path with a trailing / returns home",
        trailing.status == 303 && trailing.header? "location" == some (Web.Routes.home.link ())),
      ("site loopback: POST /theme whose form returns to a path with a query returns home",
        withQuery.status == 303 && withQuery.header? "location" == some (Web.Routes.home.link ())),
      ("site loopback: GET / with a cookie the site did not seal is in the light theme",
        homeTampered.status == 200 && inTheme homeTampered .light),
      ("site loopback: POST /theme whose cookie would pass Auth.box_max bytes still returns (303)",
        tooLong.status == 303),
      ("site loopback: POST /theme whose cookie would pass Auth.box_max bytes sets no cookie",
        (tooLong.header? "set-cookie").isNone),
      ("site loopback: over HTTPS POST /theme sets a __Host- cookie",
        (Testing.setCookie (some https) "__Host-site_prefs").isSome),
      ("site loopback: over HTTPS the preference cookie is Secure",
        httpsCookie.any (·.1.secure)) ]

/-- `App.run` of `Serve.app`, the configuration `main` runs, with no `--memory`, no `DATABASE_URL`
and no arguments: it starts, its theme cookie works, and it is sealed under `SITE_COOKIE_KEY`,
not the key `Serve.app` falls back to. -/
def liveTests : IO (List (String × Bool)) := do
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
      database := none, liveKey := none, uses := .server }
  let app := Serve.app { env, cookieKey := some testKey } (← Hmac.Key.fresh)
  let checks ← IO.mkRef []
  let ready : Http.Request :=
    { method := .get, path := (app.server.ops.readinessPath.map Testing.segments).getD [] }
  -- An error escaping a fetch ends the run as a failed check, not the whole `lake test`.
  let exit ← try
      App.run
        { app with
          server := { app.server with port := 0, cores := 1, poll_ms := 20 }
          waitForStop := some fun srv => do
            try
              let home0 ← Http.Client.fetch srv.port (pageRequest .home)
              let themed ← Http.Client.fetch srv.port (postTheme testOrigin)
              let home1 ← Http.Client.fetch srv.port (Web.Routes.home.request () () (sendBack themed))
              let css ← Http.Client.fetch srv.port Web.stylesheet.request
              let tag := (home0.header? "etag").getD ""
              let home304 ← Http.Client.fetch srv.port
                (Web.Routes.home.request () () [("if-none-match", tag)])
              let readyz ← Http.Client.fetch srv.port ready
              checks.set [
                ("site live: GET / is in the light theme", home0.status == 200 && inTheme home0 .light),
                ("site live: POST /theme answers 303", themed.status == 303),
                ("site live: its cookie is sealed under SITE_COOKIE_KEY",
                  ((prefsToken themed).bind (settings.prefs.box.unbox? (.of testKey) 0)) ==
                    some { theme := .dark }),
                ("site live: GET / with that cookie is in the dark theme",
                  home1.status == 200 && inTheme home1 .dark),
                ("site live: GET / is public, with the ETag of its body",
                  home0.header? "cache-control" == some Web.pageFreshness.render
                    && tag == Http.Static.etagOf home0.body),
                ("site live: GET / with its ETag answers 304 with no body",
                  home304.status == 304 && home304.body.isEmpty && home304.header? "etag" == some tag),
                ("site live: GET / with the theme cookie is private",
                  home1.header? "cache-control" == some "private, max-age=60"),
                ("site live: POST /theme is never stored", themed.header? "cache-control" == some "no-store"),
                ("site live: GET /style.css answers 200", css.status == 200),
                ("site live: its readiness path answers 200", readyz.status == 200) ]
            finally Lanes.block srv.stop } []
    catch e => do
      IO.eprintln s!"site live: {e}"
      pure 1
  let checks ← checks.get
  return ("site live: App.run starts on Db.Choice.none with no arguments, and stops with 0",
      exit == 0 && !checks.isEmpty) :: checks

/-- `--export` writes each file of `Web.exportTargets` into a new directory, with the bytes
`exportRouter` serves at its path, each page the server's without its theme form, and refuses a
directory that is not empty. -/
def exportTests : IO (List (String × Bool)) := do
  let tmpDir ← IO.FS.createTempDir
  let outDir := tmpDir / "dist"
  let server := Http.Loopback.ofUnit (Web.router settings)
  try
    let code ← Serve.exportToDir outDir
    let onDisk (file : List String) : IO (Option ByteArray) := do
      let path := file.foldl (· / ·) outDir
      if ← path.pathExists then return some (← IO.FS.readBinFile path) else return none
    let files ← (← outDir.walkDir).filterM fun p => return !(← p.isDir)
    let written ← match Web.exportFiles with
      | .ok expected => expected.allM fun (file, bytes) => return (← onDisk file) == some bytes
      | .error _ => pure false
    -- A second export into the same directory is refused, so no removed page lingers there.
    let again ← Serve.exportToDir outDir
    -- Each page on disk read beside the server's: the same title, navigation, theme and content.
    let pages ← Web.Here.all.mapM fun here => do
      let file := ((← onDisk (here.path ++ ["index.html"])).bind String.fromUTF8?).getD ""
      return (file, text (server.send (pageRequest here)).2)
    let shared (p : Testing.Html.Page) : List String :=
      ["title", "nav", "main"].flatMap (fun tag => (p.elements tag).map reprStr)
        ++ (p.elements "body").map (·.attr? "data-theme" |>.getD "")
    return [
      ("site export: --export exits 0 and writes one file for each export target",
        code == 0 && files.size == Web.exportTargets.length),
      ("site export: exportRouter answers each target's path with the status it should",
        Web.exportFiles.isOk),
      ("site export: each file written has the bytes exportRouter serves at its path", written),
      ("site export: each page written has the server's title, navigation, theme and content",
        pages.all fun (file, served) =>
          let onFile := (Testing.Html.parse file).map shared
          onFile.isSome && onFile == (Testing.Html.parse served).map shared),
      ("site export: each page the server shows has the theme form",
        pages.all fun (_, served) => page served (·.formFor? Web.Routes.theme () |>.isSome)),
      ("site export: no page written has a form",
        pages.all fun (file, _) => page file (·.elements "form" |>.isEmpty)),
      ("site export: each page written says it was written to disk",
        pages.all fun (file, _) => page file (·.elements "footer" |>.any (shows ·.text "Written to disk"))),
      ("site export: --export refuses a directory that is not empty", again == 1) ]
  finally
    IO.FS.removeDirAll tmpDir

/-- The proofs built, then the tests (D7), each when its turn comes. -/
def main (args : List String) : IO UInt32 :=
  Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms"],
      .tests [loopbackTests, liveTests, exportTests] ]
