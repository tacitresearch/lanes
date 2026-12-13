import Lanes
import Lanes.Testing
import Proofs.Domain
import Site.Serve

/-! `lake test`: proof & axiom gate, `Loopback.ofUnit` cookie/static/CSRF tests, live store-less `App.run` (`Db.Choice.none` with `[]` args), and `--export` static export tests. -/

open Lanes Site

def testOrigin : String := "http://127.0.0.1"

def testKeys : Auth.Keys :=
  Auth.Keys.of (Hmac.Key.of "site-test-cookie-key-32-bytes!!!".toUTF8)

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (page needle : String) : Bool := (page.splitOn needle).length > 1

def cookiePair (r : Http.Response) : String :=
  (((r.header? "set-cookie").getD "").splitOn ";").headD ""

def loopbackTests : List (String × Bool) :=
  let lb0 := Http.Loopback.ofUnit (Web.router testKeys testOrigin)
  let (lb1, homeLight) := lb0.send { method := .get, path := [] }
  let (lb2, about) := lb1.send { method := .get, path := ["about"] }
  let (_, post) := lb1.send { method := .get, path := ["posts", "lorem-ipsum"] }
  let (_, noPost) := lb1.send { method := .get, path := ["posts", "nowhere"] }
  let (lb3, css200) := lb2.send { method := .get, path := ["style.css"] }
  let etag := (css200.header? "etag").getD ""
  let (lb4, css304) := lb3.send
    { method := .get, path := ["style.css"], headers := [("if-none-match", etag)] }
  let (lb5, crossPost) := lb4.send
    { method := .post, path := ["theme"], headers := [("origin", "https://evil.example")] }
  let (lb6, toggled) := lb5.send
    { method := .post, path := ["theme"]
      headers := [("origin", testOrigin), ("referer", testOrigin ++ "/posts/lorem-ipsum")] }
  let (_, toggledElsewhere) := lb5.send
    { method := .post, path := ["theme"]
      headers := [("origin", testOrigin), ("referer", testOrigin ++ ".evil.example/x")] }
  let savedCookie := cookiePair toggled
  let (lb7, homeDark) := lb6.send
    { method := .get, path := [], headers := [("cookie", savedCookie)] }
  let (_, homeTampered) := lb7.send
    { method := .get, path := [], headers := [("cookie", "site_prefs=v2.0.9999999999.tampered")] }
  [ ("site loopback: GET / lists the posts in the light theme with security headers; GET /about answers",
      homeLight.status == 200 && shows (text homeLight) "data-theme=\"light\""
        && shows (text homeLight) "href=\"/posts/lorem-ipsum\""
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
        && homeDark.status == 200 && shows (text homeDark) "data-theme=\"dark\""),
    ("site loopback: tampered cookie falls back cleanly to default light theme",
      homeTampered.status == 200 && shows (text homeTampered) "data-theme=\"light\"") ]

def liveAndExportTests : IO (List (String × Bool)) := do
  -- Live `App.run` on ephemeral port 0 with `[]` args: NO `--memory` and NO `DATABASE_URL`.
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
      database := none, liveKey := none }
  let liveOkRef ← IO.mkRef false
  let baseCfg := Serve.appConfig testKeys (some env)
  let liveExit ← Serve.run testKeys []
    { baseCfg with
      server := { baseCfg.server with port := 0, cores := 1, poll_ms := 20 }
      waitForStop := some fun srv => do
        let home0 ← Http.Client.fetch srv.port { method := .get, path := [] }
        let postTheme ← Http.Client.fetch srv.port
          { method := .post, path := ["theme"], headers := [("origin", testOrigin)] }
        let c := cookiePair postTheme
        let home1 ← Http.Client.fetch srv.port
          { method := .get, path := [], headers := [("cookie", c)] }
        let css ← Http.Client.fetch srv.port { method := .get, path := ["style.css"] }
        let ready ← Http.Client.fetch srv.port { method := .get, path := ["readyz"] }
        liveOkRef.set (home0.status == 200 && shows (text home0) "data-theme=\"light\""
          && postTheme.status == 303 && home1.status == 200
          && shows (text home1) "data-theme=\"dark\""
          && css.status == 200 && ready.status == 200)
        Lanes.block srv.stop }
  let liveOk ← liveOkRef.get
  -- Static export `--export <dir>` writes HTML pages and stylesheet asset.
  let tmpDir ← IO.FS.createTempDir
  let outDir := tmpDir / "dist"
  let (exportExit, exportedOk) ← try
    let code ← Serve.run testKeys ["--export", outDir.toString]
    let idxExists ← (outDir / "index.html").pathExists
    let aboutExists ← (outDir / "about" / "index.html").pathExists
    let postPath := outDir / "posts" / "lorem-ipsum" / "index.html"
    let postExists ← postPath.pathExists
    let cssExists ← (outDir / "style.css").pathExists
    let idxHtml ← if idxExists then IO.FS.readFile (outDir / "index.html") else pure ""
    let aboutHtml ← if aboutExists then IO.FS.readFile (outDir / "about" / "index.html") else pure ""
    let postHtml ← if postExists then IO.FS.readFile postPath else pure ""
    let cssBody ← if cssExists then IO.FS.readFile (outDir / "style.css") else pure ""
    pure (code,
      shows idxHtml "Sed ut perspiciatis" && !shows idxHtml "action=\"/theme\"" && shows aboutHtml "About"
        && shows postHtml "Duis aute irure"
        && shows cssBody "data-theme=\"dark\"")
  finally
    IO.FS.removeDirAll tmpDir
  return [
    ("site live: App.run starts on Db.Choice.none with [] args (no --memory, no DATABASE_URL)",
      liveExit == 0 && liveOk),
    ("site export: --export writes the index, each post, and the stylesheet to disk",
      exportExit == 0 && exportedOk) ]

def main (args : List String) : IO UInt32 := do
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
      ++ Testing.Result.tests (loopbackTests ++ (← liveAndExportTests)))
