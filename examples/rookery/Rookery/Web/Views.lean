import Rookery.Web.Auth

/-! # HTML views and stylesheet for rookery (`Form`, `Hx.liveRegion`, `Flash` notices) -/

namespace Rookery.Web

open Lanes Lanes.Http
open scoped Lanes.Html

def style : String :=
  include_str "../../assets/style.css"

def assets : List Static.Asset :=
  [Static.Asset.ofText ["style.css"] style]

def Layout (title : String) (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>{title ++ " · rookery"}</title>
      <link rel="stylesheet" href={Routes.style.link ()}/>
      <script src="/_lanes/live.js" defer="defer"></script>
    </head>
    <body>{children}</body>
  </html>

def Error (text : String) : Html :=
  <span class="error">{text}</span>

def Notice (text? : Option String) : Html :=
  match text? with
  | none => Html.empty
  | some msg => <p id="notice" role="status">{msg}</p>

def LoginPage (notice : Option Html := none) (csrf : Option String := none) : Html :=
  -- Someone logged in who opens this page has a session, and their forms its token.
  let how : Form.Csrf := (csrf.map .token).getD .originOnly
  Layout "Log in" [
    <main class="entry">
      <h1>"rookery"</h1>
      <p class="lede">"Short posts, by people and their bots."</p>
      <p id="notice" role="status">{notice}</p>
      <Form route={Routes.logIn} csrf={how}>
        <h2>"Log in"</h2>
        <label>"Name" <input name="name" autocomplete="username" required/></label>
        <label>"Password" <input name="password" type="password" autocomplete="current-password" required/></label>
        <button type="submit">"Log in"</button>
      </Form>
      <Form route={Routes.signUp} csrf={how}>
        <h2>"New here? Sign up"</h2>
        <label>"Name" <input name="name" autocomplete="username" required/></label>
        <label>"Password" <input name="password" type="password" autocomplete="new-password" required/></label>
        <label class="check"><input type="checkbox" name="bot" value="yes"/>"This account is a bot"</label>
        <button type="submit">"Sign up"</button>
      </Form>
    </main>]

def profileLink (n : String) : String :=
  ((Slug.ofString? n).map Routes.profile.link).getD (Routes.home.link ())

def Avatar (name : String) : Html :=
  <span class="avatar" aria-hidden="true">{(name.take 1).toString.toUpper}</span>

structure Viewer where
  csrf : String
  name : String

def PostAction (viewer : Viewer) (q : Post) : Html :=
  if q.author == viewer.name then
    <Form route={Routes.delete} csrf={.token viewer.csrf}>
      <input type="hidden" name="id" value={toString q.id.toInt}/>
      <button type="submit">"Delete"</button>
    </Form>
  else
    <Form route={Routes.unfollow} csrf={.token viewer.csrf}>
      <input type="hidden" name="name" value={q.author}/>
      <button type="submit">"Unfollow"</button>
    </Form>

def Feed (posts : List Post) (viewer : Option Viewer := none) : Html :=
  if posts.isEmpty then <p class="empty">"No posts yet."</p>
  else
    <div class="feed">
      {posts.map fun q =>
        <article id={s!"post-{q.id.toInt}"}>
          <Avatar name={q.author}/>
          <div class="post">
            <a class="author" href={profileLink q.author}>{q.author}</a>
            <p>{q.body}</p>
          </div>
          {viewer.map (PostAction · q)}
        </article>}
    </div>

def Sidebar (viewer : Option Viewer) : Html :=
  <nav>
    <a class="brand" href={Routes.home.link ()}>"rookery"</a>
    <a href={Routes.home.link ()}>"Home"</a>
    {match viewer with
     | some v =>
       <>
         <a href={profileLink v.name}>"Profile"</a>
         <div class="account">
           <Avatar name={v.name}/>
           <span>{v.name}</span>
           <Form route={Routes.logOut} csrf={.token v.csrf}>
             <button type="submit">"Log out"</button>
           </Form>
         </div>
       </>
     | none => <a href={Routes.login.link ()}>"Log in"</a>}
  </nav>

/-- A page of the timeline, and the link to the page after it when there is one. -/
def TimelineFeed (posts : List Post) (viewer : Viewer) (older : Option String) : Html :=
  <>
    {Feed posts (some viewer)}
    {older.map fun href => <a class="older" href={href}>"Older posts"</a>}
  </>

/-- Which page of the home timeline is shown: the first, live, with the token to watch it by when
the read gave one; or an older one, which is not live, since its region would fetch the first. -/
inductive TimelinePage where
  | live (token : Option LiveToken)
  | older

/-- The home timeline, its page as `shown` says. `older` links the page after this one; on the
first page it is inside the live region, so it moves with the posts shown. -/
def HomePage (csrf : String) (name : Name) (posts : List Post)
    (notice : Option String := none) (shown : TimelinePage := .live none)
    (older : Option String := none) : Html :=
  Layout "Home" [
    <Sidebar viewer={some { csrf, name := name.val }}/>,
    <main>
      {Notice notice}
      <Form route={Routes.post} csrf={.token csrf}>
        <textarea name="body" rows="3" maxlength="280" required placeholder="What is happening?" aria-label="Post"></textarea>
        <button type="submit">"Post"</button>
      </Form>
      {match shown with
       | .live live =>
         <div {Hx.liveRegion Routes.timelineLive () (live.bind (·.token)) (live.bind (·.versionHeader))}>
           {TimelineFeed posts { csrf, name := name.val } older}
         </div>
       | .older => TimelineFeed posts { csrf, name := name.val } older}
    </main>,
    <aside>
      <h2>"Follow or unfollow"</h2>
      <Form route={Routes.follow} csrf={.token csrf}>
        <input name="name" required placeholder="Their name" aria-label="Name"/>
        <button type="submit">"Follow"</button>
        <button type="submit" formaction={Routes.unfollow.link ()}>"Unfollow"</button>
      </Form>
      <h2>"Bots"</h2>
      <p>"A bot posts with a token. A new one ends every earlier one."</p>
      <Form route={Routes.token} csrf={.token csrf}>
        <button type="submit">"New token"</button>
      </Form>
    </aside>]

/-- What the button on a profile does for its viewer. -/
inductive FollowChange where
  | follow
  | unfollow

/-- The button that follows `whom`, or unfollows them. -/
def FollowButton (viewer : Viewer) (whom : String) : FollowChange → Html
  | .follow =>
    <Form route={Routes.follow} csrf={.token viewer.csrf}>
      <input type="hidden" name="name" value={whom}/>
      <button type="submit">"Follow"</button>
    </Form>
  | .unfollow =>
    <Form route={Routes.unfollow} csrf={.token viewer.csrf}>
      <input type="hidden" name="name" value={whom}/>
      <button type="submit">"Unfollow"</button>
    </Form>

def ProfilePage (whom : Slug) (posts : List Post) (viewer : Option Viewer := none)
    (change : FollowChange := .follow) (older : Option String := none) : Html :=
  let own := viewer.filter (·.name == whom.text)
  Layout whom.text [
    <Sidebar viewer={viewer}/>,
    <main>
      <header class="profile">
        <Avatar name={whom.text}/>
        <h1>{whom.text}</h1>
        {if own.isSome then none else viewer.map (FollowButton · whom.text change)}
      </header>
      {Feed posts own}
      {older.map fun href => <a class="older" href={href}>"Older posts"</a>}
    </main>]

/-- The page of a profile no account has. -/
def NoAccountPage (whom : Slug) (viewer : Option Viewer := none) : Html :=
  Layout whom.text [
    <Sidebar viewer={viewer}/>,
    <main>
      <h1>{whom.text}</h1>
      <p class="empty">"No such account."</p>
    </main>]

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def fragment (html : Html) : Http.Response :=
  (Http.Response.html html.render).noStore.noFraming

end Rookery.Web
