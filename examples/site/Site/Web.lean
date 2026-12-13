import Lanes

/-! Store-less web site (`S = Unit`, `Cmd = Db.NoCmd`): AEAD-encrypted cookie preferences (`Auth.box` / `Auth.unbox?`), an embedded stylesheet (`Endpoint.static`), and static site export of a small blog. -/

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
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

structure Post where
  slug : Http.Slug
  title : String
  date : String
  summary : String
  paragraphs : List String

def posts : List Post :=
  [ { slug := ⟨"lorem-ipsum", by decide⟩
      title := "Lorem ipsum dolor sit amet"
      date := "12 March 2026"
      summary := "Consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua."
      paragraphs :=
        [ "Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua. Ut enim ad minim veniam, quis nostrud exercitation ullamco laboris nisi ut aliquip ex ea commodo consequat.",
          "Duis aute irure dolor in reprehenderit in voluptate velit esse cillum dolore eu fugiat nulla pariatur. Excepteur sint occaecat cupidatat non proident, sunt in culpa qui officia deserunt mollit anim id est laborum.",
          "Curabitur pretium tincidunt lacus. Nulla gravida orci a odio. Nullam varius, turpis et commodo pharetra, est eros bibendum elit, nec luctus magna felis sollicitudin mauris." ] },
    { slug := ⟨"sed-ut-perspiciatis", by decide⟩
      title := "Sed ut perspiciatis unde omnis"
      date := "27 February 2026"
      summary := "Iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam."
      paragraphs :=
        [ "Sed ut perspiciatis unde omnis iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam, eaque ipsa quae ab illo inventore veritatis et quasi architecto beatae vitae dicta sunt explicabo.",
          "Nemo enim ipsam voluptatem quia voluptas sit aspernatur aut odit aut fugit, sed quia consequuntur magni dolores eos qui ratione voluptatem sequi nesciunt.",
          "Neque porro quisquam est, qui dolorem ipsum quia dolor sit amet, consectetur, adipisci velit, sed quia non numquam eius modi tempora incidunt ut labore et dolore magnam aliquam quaerat voluptatem." ] },
    { slug := ⟨"at-vero-eos", by decide⟩
      title := "At vero eos et accusamus"
      date := "9 January 2026"
      summary := "Et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti."
      paragraphs :=
        [ "At vero eos et accusamus et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti quos dolores et quas molestias excepturi sint occaecati cupiditate non provident.",
          "Similique sunt in culpa qui officia deserunt mollitia animi, id est laborum et dolorum fuga. Et harum quidem rerum facilis est et expedita distinctio.",
          "Nam libero tempore, cum soluta nobis est eligendi optio cumque nihil impedit quo minus id quod maxime placeat facere possimus, omnis voluptas assumenda est, omnis dolor repellendus." ] } ]

namespace Routes

def home : Http.Route Unit := .get .root
def about : Http.Route Unit := .get (.seg "about")
def post : Http.Route Http.Slug := .get ("posts" /> .slug)
def theme : Http.Route Unit := .post (.seg "theme")

end Routes

inductive Host where
  | server
  | files
  deriving DecidableEq

def Layout (title : String) (prefs : SessionPrefs) (body : Html) (host : Host := .server) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>{title}</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body data-theme={prefs.theme.name}>
      <header class="site-header">
        <a class="brand" href={Routes.home.link ()}>"Lorem Ipsum"</a>
        <nav><a href={Routes.about.link ()}>"About"</a></nav>
        {match host with
         | .server =>
           <Form route={Routes.theme} csrf={.originOnly}>
             <button type="submit">{s!"{prefs.theme.toggle.name.capitalize} theme"}</button>
           </Form>
         | .files => Html.empty}
      </header>
      <main>{body}</main>
      <footer class="site-footer">
        {match host with
         | .server => "Served by Lanes with no database."
         | .files => "Written to disk by Lanes."}
      </footer>
    </body>
  </html>

def HomePage (prefs : SessionPrefs) (host : Host := .server) : Html :=
  Layout (host := host) "Lorem Ipsum" prefs
    <>
      <h1>"Lorem Ipsum"</h1>
      <p class="lede">"Notes on dolor, sit and amet."</p>
      <ul class="posts">
        {posts.map fun p =>
          <li>
            <span class="meta">{p.date}</span>
            <h2><a href={Routes.post.link p.slug}>{p.title}</a></h2>
            <p>{p.summary}</p>
          </li>}
      </ul>
    </>

def PostPage (prefs : SessionPrefs) (p : Post) (host : Host := .server) : Html :=
  Layout (host := host) s!"{p.title} · Lorem Ipsum" prefs
    <article>
      <h1>{p.title}</h1>
      <span class="meta">{p.date}</span>
      {p.paragraphs.map fun text => <p>{text}</p>}
      <a class="back" href={Routes.home.link ()}>"← All posts"</a>
    </article>

def NotFoundPage (prefs : SessionPrefs) (host : Host := .server) : Html :=
  Layout (host := host) "Not found · Lorem Ipsum" prefs
    <>
      <h1>"Not found"</h1>
      <p class="lede">"No post lives at this address."</p>
      <a class="back" href={Routes.home.link ()}>"← All posts"</a>
    </>

def AboutPage (prefs : SessionPrefs) (host : Host := .server) : Html :=
  Layout (host := host) "About · Lorem Ipsum" prefs
    <article>
      <h1>"About"</h1>
      <p>"A blog with no database: its posts are values in the program, its pages are served by a Lanes router, and the same pages are written to disk by the static export."</p>
      <p>"The theme you choose is kept in an encrypted cookie."</p>
    </article>

def returnPath (origin : String) (req : Http.Request) : String :=
  match (req.header? "referer").bind (·.dropPrefix? origin) with
  | some rest =>
    let path := rest.toString
    if path.startsWith "/" && !path.startsWith "//" then path else Routes.home.link ()
  | none => Routes.home.link ()

abbrev Router := Http.Router Unit String Db.NoCmd

/-- The blog's pages as `host` shows them, with the preferences `prefsOf` reads from a request. -/
def pages (host : Host) (prefsOf : Nat → Http.Request → SessionPrefs) :
    List (Http.Endpoint Unit String Db.NoCmd) := [
  .read "home" Routes.home .anon fun r =>
    return .html (HomePage (prefsOf r.arrived_s r.request) host).document,
  .read "about" Routes.about .anon fun r =>
    return .html (AboutPage (prefsOf r.arrived_s r.request) host).document,
  .read "post" Routes.post .anon fun r =>
    let prefs := prefsOf r.arrived_s r.request
    match posts.find? (·.slug == r.captures) with
    | some p => return .html (PostPage prefs p host).document
    | none => return .html (NotFoundPage prefs host).document 404 ]

def subRouter (keys : Auth.Keys) (origin : String) :
    Http.SubRouter Unit String Db.NoCmd where
  name := "site"
  auth := { origin := some origin }
  endpoints := pages .server (readPrefs keys) ++ [
    .write "theme" Routes.theme .anon fun r =>
      let cur := readPrefs keys r.arrived_s r.request
      let next : SessionPrefs := { theme := cur.theme.toggle }
      return writePrefsCookie keys origin r.arrived_s next
        (.redirect (returnPath origin r.request)),
    .static "assets" [stylesheet]
  ]

def router (keys : Auth.Keys) (origin : String) : Router :=
  Http.Router.of [(subRouter keys origin).mount]

/-- The site as a static host serves it, which `--export` writes out: the same pages and
stylesheet, the default preferences, and no theme form, since nothing there takes a `POST`. -/
def exportRouter : Router :=
  Http.Router.of [({ name := "export"
                     endpoints := pages .files (fun _ _ => {}) ++ [.static "assets" [stylesheet]] } :
                    Http.SubRouter Unit String Db.NoCmd).mount]

/-- The request path of each page the export writes, printed by its route. -/
def exportPaths : List (List String) :=
  [Routes.home.path.print (), Routes.about.path.print ()]
    ++ posts.map (Routes.post.path.print ·.slug)

/-- A path no post lives at. The export writes `exportRouter`'s answer there to `404.html`, which
static hosts serve for a path they do not have. -/
def notFoundPath : List String := Routes.post.path.print ⟨"not-found", by decide⟩

/-- What the export writes: each file, the path `exportRouter` serves it at, and the status it
answers there. A page is `index.html` in its directory, which static hosts serve for the directory. -/
def exportTargets : List (List String × List String × Nat) :=
  exportPaths.map (fun path => (path ++ ["index.html"], path, 200))
    ++ [(stylesheet.path, stylesheet.path, 200), (["404.html"], notFoundPath, 404)]

/-- Each file of the export with the body `exportRouter` serves at its path (`Loopback.ofUnit`),
or the first path that does not answer the status it should. -/
def exportFiles : Except String (List (List String × ByteArray)) :=
  let lb := Http.Loopback.ofUnit exportRouter
  exportTargets.mapM fun (file, path, status) =>
    let resp := (lb.send { method := .get, path }).2
    if resp.status == status then .ok (file, resp.body)
    else .error s!"GET /{"/".intercalate path} answered {resp.status}, not {status}"

end Site.Web
