import Rookery.Web.Auth

/-! # HTML views and stylesheet for rookery (`Form.form`, `Hx.liveRegion`, `Flash` notices) -/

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
  Layout "Log in" [
    <main class="entry">
      <h1>"rookery"</h1>
      <p class="lede">"Short posts, by people and their bots."</p>
      <p id="notice" role="status">{notice}</p>
      {Form.form Routes.logIn () (csrf := csrf) (children := [
        <h2>"Log in"</h2>,
        <label>"Name" <input name="name" autocomplete="username" required/></label>,
        <label>"Password" <input name="password" type="password" autocomplete="current-password" required/></label>,
        <button type="submit">"Log in"</button>])}
      {Form.form Routes.signUp () (csrf := csrf) (children := [
        <h2>"New here? Sign up"</h2>,
        <label>"Name" <input name="name" autocomplete="username" required/></label>,
        <label>"Password" <input name="password" type="password" autocomplete="new-password" required/></label>,
        <label class="check"><input type="checkbox" name="bot" value="yes"/>"This account is a bot"</label>,
        <button type="submit">"Sign up"</button>])}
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
    Form.form Routes.delete () (csrf := some viewer.csrf) (children := [
      <input type="hidden" name="id" value={toString q.id.toInt}/>,
      <button type="submit">"Delete"</button>])
  else
    Form.form Routes.unfollow () (csrf := some viewer.csrf) (children := [
      <input type="hidden" name="name" value={q.author}/>,
      <button type="submit">"Unfollow"</button>])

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
           {Form.form Routes.logOut () (csrf := some v.csrf) (children := [
             <button type="submit">"Log out"</button>])}
         </div>
       </>
     | none => <a href={Routes.login.link ()}>"Log in"</a>}
  </nav>

def HomePage (csrf : String) (name : Name) (posts : List Post)
    (notice : Option String := none)
    (live : Option LiveToken := none) : Html :=
  Layout "Home" [
    <Sidebar viewer={some { csrf, name := name.val }}/>,
    <main>
      {Notice notice}
      {Form.form Routes.post () (csrf := some csrf) (children := [
        <textarea name="body" rows="3" maxlength="280" required placeholder="What is happening?" aria-label="Post"></textarea>,
        <button type="submit">"Post"</button>])}
      <div {Hx.liveRegion Routes.timelineLive () (live.bind (·.token)) (live.bind (·.versionHeader))}>
        {Feed posts (some { csrf, name := name.val })}
      </div>
    </main>,
    <aside>
      <h2>"Follow or unfollow"</h2>
      {Form.form Routes.follow () (csrf := some csrf) (children := [
        <input name="name" required placeholder="Their name" aria-label="Name"/>,
        <button type="submit">"Follow"</button>,
        <button type="submit" formaction={Routes.unfollow.link ()}>"Unfollow"</button>])}
      <h2>"Bots"</h2>
      <p>"A bot posts with a token. A new one ends every earlier one."</p>
      {Form.form Routes.token () (csrf := some csrf) (children := [
        <button type="submit">"New token"</button>])}
    </aside>]

def FollowButtons (viewer : Viewer) (whom : String) : Html :=
  Form.form Routes.follow () (csrf := some viewer.csrf) (children := [
    <input type="hidden" name="name" value={whom}/>,
    <button type="submit">"Follow"</button>,
    <button type="submit" formaction={Routes.unfollow.link ()}>"Unfollow"</button>])

def ProfilePage (whom : Slug) (posts : List Post) (viewer : Option Viewer := none)
    (older : Option String := none) : Html :=
  let own := viewer.filter (·.name == whom.text)
  Layout whom.text [
    <Sidebar viewer={viewer}/>,
    <main>
      <header class="profile">
        <Avatar name={whom.text}/>
        <h1>{whom.text}</h1>
        {if own.isSome then none else viewer.map (FollowButtons · whom.text)}
      </header>
      {Feed posts own}
      {older.map fun href => <a class="older" href={href}>"Older posts"</a>}
    </main>]

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def fragment (html : Html) : Http.Response :=
  (Http.Response.html html.render).noStore.noFraming

end Rookery.Web
