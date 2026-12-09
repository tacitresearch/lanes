import Lanes

/-! Store-less web site (`S = Unit`, `Cmd = Db.NoCmd`): AEAD-encrypted cookie preferences (`Auth.box` / `Auth.unbox?`), `Endpoint.static` stylesheet, and static site export. -/

namespace Site.Web

open Lanes
open scoped Lanes.Html

inductive Theme where
  | light
  | dark
  deriving DecidableEq, Repr

def Theme.name : Theme → String
  | .light => "light"
  | .dark => "dark"

def Theme.toggle : Theme → Theme
  | .light => .dark
  | .dark => .light

structure SessionPrefs where
  theme : Theme := .light
  deriving DecidableEq, Repr

def SessionPrefs.encode : SessionPrefs → ByteArray
  | { theme := .light } => ⟨#[0]⟩
  | { theme := .dark } => ⟨#[1]⟩

def SessionPrefs.decode? (b : ByteArray) : Option SessionPrefs :=
  if b == ⟨#[0]⟩ then some { theme := .light }
  else if b == ⟨#[1]⟩ then some { theme := .dark }
  else none

def prefsPurpose : Auth.Purpose := ⟨"site-prefs", by decide⟩
def prefsScope : String := "prefs"
def prefsCookieName : String := "site_prefs"
def prefsTtl_s : Nat := 30 * 24 * 3600

def boxPrefs (keys : Auth.Keys) (now_s : Nat) (prefs : SessionPrefs) : String :=
  Auth.box keys prefsPurpose (now_s + prefsTtl_s) prefs.encode prefsScope

def unboxPrefs? (keys : Auth.Keys) (now_s : Nat) (token : String) : Option SessionPrefs :=
  (Auth.unbox? keys prefsPurpose now_s token prefsScope).bind SessionPrefs.decode?

def readPrefs (keys : Auth.Keys) (now_s : Nat) (req : Http.Request) : SessionPrefs :=
  ((req.cookie? prefsCookieName).bind (unboxPrefs? keys now_s)).getD {}

def writePrefsCookie (keys : Auth.Keys) (origin : String) (now_s : Nat)
    (prefs : SessionPrefs) (resp : Http.Response) : Http.Response :=
  resp.setCookie {
    name := prefsCookieName
    value := boxPrefs keys now_s prefs
    maxAge_s := some prefsTtl_s
    httpOnly := true
    secure := origin.startsWith "https://"
    sameSite := .lax
  }

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"]
    "body[data-theme=\"dark\"]{background:#111;color:#eee}body[data-theme=\"light\"]{background:#fafafa;color:#111}\n"

namespace Routes

def home : Http.TypedRoute Unit Unit := .get .root
def guide : Http.TypedRoute Unit Unit := .get (.seg "guide")
def theme : Http.TypedRoute Unit Unit := .post (.seg "theme")

end Routes

def Layout (title : String) (prefs : SessionPrefs) (body : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>{title}</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body data-theme={prefs.theme.name}>
      <nav>
        <a href={Routes.home.link ()}>"Home"</a>
        " · "
        <a href={Routes.guide.link ()}>"Guide"</a>
      </nav>
      <main>{body}</main>
      <form route={Routes.theme}>
        <button type="submit">{s!"Switch to {prefs.theme.toggle.name}"}</button>
      </form>
    </body>
  </html>

def HomePage (prefs : SessionPrefs) : Html :=
  Layout "Site — Home" prefs
    <>
      <h1>"Store-less Lanes site"</h1>
      <p>{s!"Active theme: {prefs.theme.name}"}</p>
    </>

def GuidePage (prefs : SessionPrefs) : Html :=
  Layout "Site — Guide" prefs
    <>
      <h1>"Guide"</h1>
      <p>"Served with Db.Choice.none, AEAD session cookies, and static export."</p>
    </>

abbrev Router := Http.Router Unit Db.NoCmd String

def subRouter (keys : Auth.Keys) (origin : String) :
    Http.SubRouter Unit Db.NoCmd Unit String where
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon {} fun () () ctx () =>
      let prefs := readPrefs keys ctx.arrived_s ctx.request
      return .html (HomePage prefs).document,
    .read "guide" Routes.guide .anon {} fun () () ctx () =>
      let prefs := readPrefs keys ctx.arrived_s ctx.request
      return .html (GuidePage prefs).document,
    .write "theme" Routes.theme .anon {} fun () () ctx () =>
      let cur := readPrefs keys ctx.arrived_s ctx.request
      let next : SessionPrefs := { theme := cur.theme.toggle }
      return writePrefsCookie keys origin ctx.arrived_s next (.html (HomePage next).document),
    .static "assets" [stylesheet]
  ]

def router (keys : Auth.Keys) (origin : String) : Router :=
  Http.Router.of (subRouter keys origin).mount

def exportFiles : List (List String × ByteArray) :=
  [ (["index.html"], (HomePage {}).document.toUTF8),
    (["guide", "index.html"], (GuidePage {}).document.toUTF8),
    (stylesheet.path, stylesheet.body) ]

end Site.Web
