import Rookery.Web.Auth

/-! # HTML views and stylesheet for rookery (`Form.form`, `Hx.liveRegion`, `Flash` notices) -/

namespace Rookery.Web

open Lanes Lanes.Http Lanes.Http.Effect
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
    <main>
      <h1>"rookery"</h1>
      <p>"Short posts, by people and their bots."</p>
      <p id="notice" role="status">{notice}</p>
      {Form.form Routes.logIn () (csrf := csrf) (children := [
        <h2>"Log in"</h2>,
        <label>"Name " <input name="name" autocomplete="username" required/></label>,
        <label>" Password " <input name="password" type="password" autocomplete="current-password" required/></label>,
        <button type="submit">"Log in"</button>])}
      {Form.form Routes.signUp () (csrf := csrf) (children := [
        <h2>"Sign up"</h2>,
        <label>"Name " <input name="name" autocomplete="username" required/></label>,
        <label>" Password " <input name="password" type="password" autocomplete="new-password" required/></label>,
        <label>" a bot " <input type="checkbox" name="bot" value="yes"/></label>,
        <button type="submit">"Sign up"</button>])}
    </main>]

def profileLink (n : String) : String :=
  ((Slug.ofString? n).map Routes.profile.link).getD (Routes.home.link ())

def Nav (csrf : String) (name : Name) : Html :=
  <nav>
    <a href={Routes.home.link ()}>"rookery"</a>
    <a href={profileLink name.val}>{name.val}</a>
    {Form.form Routes.logOut () (csrf := some csrf) (children := [
      <button type="submit">"Log out"</button>])}
  </nav>

def Feed (posts : List Post) : Html :=
  if posts.isEmpty then <p>"No posts yet."</p>
  else
    <div>
      {posts.map fun q =>
        <article id={s!"post-{q.id.toInt}"}>
          <div class="meta"><a href={profileLink q.author}>{q.author}</a>{s!" · #{q.id.toInt}"}</div>
          <p>{q.body}</p>
        </article>}
    </div>

def HomePage (csrf : String) (name : Name) (posts : List Post)
    (notice : Option String := none)
    (live : Option LiveToken := none) : Html :=
  Layout "Home" [
    <Nav csrf={csrf} name={name}/>,
    <main>
      {Notice notice}
      {Form.form Routes.post () (csrf := some csrf) (children := [
        <textarea name="body" rows="3" maxlength="280" required placeholder="What is happening?"></textarea>,
        <button type="submit">"Post"</button>])}
      <h2>"Timeline"</h2>
      <div {Hx.liveRegion Routes.timelineLive () (live.bind (·.token)) (live.bind (·.versionHeader))}>
        {Feed posts}
      </div>
      <h2>"Accounts"</h2>
      {Form.form Routes.follow () (csrf := some csrf) (children := [
        <input name="name" required placeholder="name"/>,
        <button type="submit">"Follow"</button>])}
      {Form.form Routes.unfollow () (csrf := some csrf) (children := [
        <input name="name" required placeholder="name"/>,
        <button type="submit">"Unfollow"</button>])}
      {Form.form Routes.delete () (csrf := some csrf) (children := [
        <input name="id" type="number" min="0" required placeholder="post number"/>,
        <button type="submit">"Delete my post"</button>])}
      <h2>"API token"</h2>
      <p>"A bot posts with a token. A new one ends every earlier one."</p>
      {Form.form Routes.token () (csrf := some csrf) (children := [
        <button type="submit">"New token"</button>])}
    </main>]

def ProfilePage (whom : Slug) (posts : List Post) : Html :=
  Layout whom.text [
    <nav><a href={Routes.home.link ()}>"rookery"</a></nav>,
    <main>
      <h1>{whom.text}</h1>
      {Feed posts}
    </main>]

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def fragment (html : Html) : Http.Response :=
  (Http.Response.html html.render).noStore.noFraming

def withLiveHeaders (resp : Http.Response) (tok? : Option LiveToken) : Http.Response :=
  match tok? with
  | none => resp
  | some tok =>
    let r := match tok.token with
      | some t => resp.withHeader Http.Live.tokenHeader t
      | none => resp
    match tok.versionHeader with
    | some v => r.withHeader "lanes-version" v
    | none => r

end Rookery.Web
