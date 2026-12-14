import Lanes

/-!
# The site on the web

A blog with no database (`S = Unit`, `Cmd = Db.NoCmd`): its posts are values in the program
(`posts`), its pages are served by `router` and written to disk by `exportRouter`, and the theme a
reader picks is kept in an encrypted cookie (`prefsBox`, an `Auth.Box`). The stylesheet is an
embedded asset (`Endpoint.static`).
-/

namespace Site.Web

open Lanes
open scoped Lanes.Html

/-- A colour scheme of the pages. -/
lanes_data inductive Theme where
  | light
  | dark
  deriving ToJson, FromJson, DecidableEq, Repr

/-- The theme's name, as the stylesheet's `data-theme` selectors read it. -/
def Theme.name : Theme → String
  | .light => "light"
  | .dark => "dark"

/-- The other theme. -/
def Theme.toggle : Theme → Theme
  | .light => .dark
  | .dark => .light

/-- What a reader picked, kept in their cookie: the default when they have picked nothing. -/
lanes_data structure SessionPrefs where
  theme : Theme := .light
  deriving ToJson, FromJson, DecidableEq, Repr

/-- What the router is configured with: the keys the preference cookie is sealed under, and the
public origin, whose writes alone are taken. -/
structure Settings where
  keys : Auth.Keys
  origin : String

/-- Whether browsers reach the site over HTTPS, so that its cookie is `Secure` and `__Host-`. -/
def Settings.secure (s : Settings) : Bool := s.origin.startsWith "https://"

/-- The preference cookie's tokens: `SessionPrefs`, sealed for the site's own purpose. -/
def prefsBox : Auth.Box SessionPrefs := ⟨{ name := "site-prefs" }⟩

/-- The preference cookie's name: `__Host-` over HTTPS (`Http.hostCookie`). -/
def prefsCookieName (secure : Bool) : String := Http.hostCookie "site_prefs" secure

/-- How long a preference is kept: thirty days. -/
def prefsTtl_s : Nat := 30 * 24 * 3600

/-- The preferences the request's cookie carries, sealed under `s.keys` and not expired at
`now_s`; the default when there is none, or it does not open. -/
def readPrefs (s : Settings) (now_s : Nat) (req : Http.Request) : SessionPrefs :=
  ((req.cookie? (prefsCookieName s.secure)).bind (prefsBox.unbox? s.keys now_s)).getD {}

/-- `resp` with the cookie of `prefs`, or a refusal if their token would pass `Auth.box_max`
bytes, which no `SessionPrefs` comes near. -/
def writePrefsCookie (s : Settings) (now_s : Nat) (prefs : SessionPrefs) (resp : Http.Response) :
    Http.Response :=
  match prefsBox.box s.keys (now_s + prefsTtl_s) prefs with
  | some token =>
    resp.setCookie {
      name := prefsCookieName s.secure
      value := token
      maxAge_s := some prefsTtl_s
      httpOnly := true
      secure := s.secure
      sameSite := .lax
    }
  | none => .text "preferences too large\n" 500

/-- The pages' stylesheet, `assets/style.css`, served from the router. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- A post of the blog. -/
structure Post where
  slug : Http.Slug
  title : String
  /-- The date as the page prints it. -/
  dateText : String
  summary : String
  paragraphs : List String

/-- Every post, newest first. -/
def posts : List Post :=
  [ { slug := ⟨"lorem-ipsum", by decide⟩
      title := "Lorem ipsum dolor sit amet"
      dateText := "12 March 2026"
      summary := "Consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua."
      paragraphs :=
        [ "Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do eiusmod tempor incididunt ut labore et dolore magna aliqua. Ut enim ad minim veniam, quis nostrud exercitation ullamco laboris nisi ut aliquip ex ea commodo consequat.",
          "Duis aute irure dolor in reprehenderit in voluptate velit esse cillum dolore eu fugiat nulla pariatur. Excepteur sint occaecat cupidatat non proident, sunt in culpa qui officia deserunt mollit anim id est laborum.",
          "Curabitur pretium tincidunt lacus. Nulla gravida orci a odio. Nullam varius, turpis et commodo pharetra, est eros bibendum elit, nec luctus magna felis sollicitudin mauris." ] },
    { slug := ⟨"sed-ut-perspiciatis", by decide⟩
      title := "Sed ut perspiciatis unde omnis"
      dateText := "27 February 2026"
      summary := "Iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam."
      paragraphs :=
        [ "Sed ut perspiciatis unde omnis iste natus error sit voluptatem accusantium doloremque laudantium, totam rem aperiam, eaque ipsa quae ab illo inventore veritatis et quasi architecto beatae vitae dicta sunt explicabo.",
          "Nemo enim ipsam voluptatem quia voluptas sit aspernatur aut odit aut fugit, sed quia consequuntur magni dolores eos qui ratione voluptatem sequi nesciunt.",
          "Neque porro quisquam est, qui dolorem ipsum quia dolor sit amet, consectetur, adipisci velit, sed quia non numquam eius modi tempora incidunt ut labore et dolore magnam aliquam quaerat voluptatem." ] },
    { slug := ⟨"at-vero-eos", by decide⟩
      title := "At vero eos et accusamus"
      dateText := "9 January 2026"
      summary := "Et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti."
      paragraphs :=
        [ "At vero eos et accusamus et iusto odio dignissimos ducimus qui blanditiis praesentium voluptatum deleniti atque corrupti quos dolores et quas molestias excepturi sint occaecati cupiditate non provident.",
          "Similique sunt in culpa qui officia deserunt mollitia animi, id est laborum et dolorum fuga. Et harum quidem rerum facilis est et expedita distinctio.",
          "Nam libero tempore, cum soluta nobis est eligendi optio cumque nihil impedit quo minus id quod maxime placeat facere possimus, omnis voluptas assumenda est, omnis dolor repellendus." ] } ]

namespace Routes

/-- `GET /`: the list of posts. -/
def home : Http.Route Unit := .get .root
/-- `GET /about`. -/
def about : Http.Route Unit := .get (.seg "about")
/-- `GET /posts/<slug>`: a post. -/
def post : Http.Route Http.Slug := .get ("posts" /> .slug)
/-- `POST /theme`: the other theme, then back to the page the form is on. -/
def theme : Http.Route Unit := .post (.seg "theme")

end Routes

/-- A page of the site, by its route: where a page's theme form returns to, and what the export
writes. -/
inductive Here where
  | home
  | about
  | post (slug : Http.Slug)
  deriving DecidableEq, Repr

/-- The path of the page, printed by its route. -/
def Here.link : Here → String
  | .home => Routes.home.link ()
  | .about => Routes.about.link ()
  | .post slug => Routes.post.link slug

/-- The page whose path `link` is, matched by the routes; none for a path no page has. -/
def Here.ofLink? (link : String) : Option Here :=
  let segs := (link.splitOn "/").filter (· != "")
  ((Routes.home.matchPath? segs).map fun () => Here.home)
    <|> ((Routes.about.matchPath? segs).map fun () => Here.about)
    <|> ((Routes.post.matchPath? segs).map Here.post)

/-- Send the browser to the page (`303`), by its typed route. -/
def Here.redirect (request : Http.Request) : Here → Http.Response
  | .home => Http.Response.redirectFor request Routes.home ()
  | .about => Http.Response.redirectFor request Routes.about ()
  | .post slug => Http.Response.redirectFor request Routes.post slug

/-- Every page the site has: the home page, the about page, and each post. -/
def Here.all : List Here := [.home, .about] ++ posts.map (.post ·.slug)

/-- Where a page is shown: by the server, with the theme form, or as a file a static host serves,
without it, since nothing there takes a `POST`. -/
inductive Host where
  | server
  | files
  deriving DecidableEq

/-- The form that switches to the other theme and returns to `here`. -/
def ThemeForm (prefs : SessionPrefs) (here : Here) : Html :=
  <Form route={Routes.theme} csrf={.originOnly}>
    <input type="hidden" name="back" value={here.link}/>
    <button type="submit">{s!"{prefs.theme.toggle.name.capitalize} theme"}</button>
  </Form>

/-- Every page: its title, the header with the theme form when the server shows it, `body`, and
the footer that says how it was shown. -/
def Layout (title : String) (prefs : SessionPrefs) (here : Here) (host : Host) (body : Html) : Html :=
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
         | .server => ThemeForm prefs here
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

/-- The list of posts. -/
def HomePage (prefs : SessionPrefs) (host : Host) : Html :=
  Layout "Lorem Ipsum" prefs .home host
    <>
      <h1>"Lorem Ipsum"</h1>
      <p class="lede">"Notes on dolor, sit and amet."</p>
      <ul class="posts">
        {posts.map fun p =>
          <li>
            <span class="meta">{p.dateText}</span>
            <h2><a href={Routes.post.link p.slug}>{p.title}</a></h2>
            <p>{p.summary}</p>
          </li>}
      </ul>
    </>

/-- The post `p`. -/
def PostPage (prefs : SessionPrefs) (p : Post) (host : Host) : Html :=
  Layout s!"{p.title} · Lorem Ipsum" prefs (.post p.slug) host
    <article>
      <h1>{p.title}</h1>
      <span class="meta">{p.dateText}</span>
      {p.paragraphs.map fun text => <p>{text}</p>}
      <a class="back" href={Routes.home.link ()}>"← All posts"</a>
    </article>

/-- The page at `/posts/<slug>` when no post has `slug`. -/
def NotFoundPage (prefs : SessionPrefs) (slug : Http.Slug) (host : Host) : Html :=
  Layout "Not found · Lorem Ipsum" prefs (.post slug) host
    <>
      <h1>"Not found"</h1>
      <p class="lede">"No post lives at this address."</p>
      <a class="back" href={Routes.home.link ()}>"← All posts"</a>
    </>

/-- What the site is. -/
def AboutPage (prefs : SessionPrefs) (host : Host) : Html :=
  Layout "About · Lorem Ipsum" prefs .about host
    <article>
      <h1>"About"</h1>
      <p>"A blog with no database: its posts are values in the program, its pages are served by a Lanes router, and the same pages are written to disk by the static export."</p>
      <p>"The theme you choose is kept in an encrypted cookie."</p>
    </article>

/-- The page `here` as `host` shows it under `prefs`: `200`, or `404` for a post no one wrote. -/
def Here.response (prefs : SessionPrefs) (host : Host) : Here → Http.Response
  | .home => .html (HomePage prefs host).document
  | .about => .html (AboutPage prefs host).document
  | .post slug =>
    match posts.find? (·.slug == slug) with
    | some p => .html (PostPage prefs p host).document
    | none => .html (NotFoundPage prefs slug host).document 404

/-- The router's type: no table, no abort and no command. -/
abbrev Router := Http.Router Unit Empty Db.NoCmd

/-- The blog's pages as `host` shows them, with the preferences `prefsOf` reads from a request at
the second it arrived. -/
def pages (host : Host) (prefsOf : Nat → Http.Request → SessionPrefs) :
    List (Http.Endpoint Unit Empty Db.NoCmd) := [
  .read "home" Routes.home .anon fun r =>
    return Here.home.response (prefsOf r.arrived_s r.request) host,
  .read "about" Routes.about .anon fun r =>
    return Here.about.response (prefsOf r.arrived_s r.request) host,
  .read "post" Routes.post .anon fun r =>
    return (Here.post r.captures).response (prefsOf r.arrived_s r.request) host ]

/-- The form's page to return to (`back`); a form that names no page returns home. -/
def backForm : Form.Parser Here := Form.parseOption "back" Here.ofLink? "names no page"

/-- Switch the reader's cookie to the other theme and send them back to the page the form is on
(`303`). -/
def theme (s : Settings) (now_s : Nat) (request : Http.Request) : Http.Response :=
  let next : SessionPrefs := { theme := (readPrefs s now_s request).theme.toggle }
  let back := (Form.run backForm request).toOption.getD .home
  writePrefsCookie s now_s next (back.redirect request)

/-- The pages, the theme form's route and the stylesheet, each write checked against `s.origin`. -/
def subRouter (s : Settings) : Http.SubRouter Unit Empty Db.NoCmd where
  name := "site"
  auth := { origin := some s.origin }
  endpoints := pages .server (readPrefs s) ++ [
    .write "theme" Routes.theme .anon fun r => return theme s r.arrived_s r.request,
    .static "assets" [stylesheet]
  ]

/-- The site's router under `s`. -/
def router (s : Settings) : Router :=
  Http.Router.of [(subRouter s).mount]

/-- The site as a static host serves it, which `--export` writes out: the same pages and
stylesheet, the default preferences, and no theme form. -/
def exportRouter : Router :=
  Http.Router.of [({ name := "export"
                     endpoints := pages .files (fun _ _ => {}) ++ [.static "assets" [stylesheet]] } :
                    Http.SubRouter Unit Empty Db.NoCmd).mount]

/-- A path no post lives at. The export writes `exportRouter`'s answer there to `404.html`, which
static hosts serve for a path they do not have. -/
def notFoundSlug : Http.Slug := ⟨"not-found", by decide⟩

/-- A file the export writes: the path `exportRouter` serves it at, and the status it answers
there. -/
structure ExportTarget where
  file : List String
  path : List String
  status : Nat

/-- What the export writes: each page of `Here.all` as `index.html` in its directory, which
static hosts serve for the directory, the stylesheet, and `404.html`. -/
def exportTargets : List ExportTarget :=
  Here.all.map (fun here =>
      let path := (here.link.splitOn "/").filter (· != "")
      { file := path ++ ["index.html"], path, status := 200 })
    ++ [{ file := stylesheet.path, path := stylesheet.path, status := 200 },
        { file := ["404.html"], path := Routes.post.path.print notFoundSlug, status := 404 }]

/-- Each file of the export with the body `exportRouter` serves at its path (`Loopback.ofUnit`),
or the first path that does not answer the status it should. -/
def exportFiles : Except String (List (List String × ByteArray)) :=
  let lb := Http.Loopback.ofUnit exportRouter
  exportTargets.mapM fun t =>
    let resp := (lb.send { method := .get, path := t.path }).2
    if resp.status == t.status then .ok (t.file, resp.body)
    else .error s!"GET /{"/".intercalate t.path} answered {resp.status}, not {t.status}"

end Site.Web
