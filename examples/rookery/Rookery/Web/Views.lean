import Rookery.Web.Auth

/-! # HTML views and stylesheet for rookery -/

namespace Rookery.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-! ## Views -/

def style : String :=
  "body{font-family:system-ui,sans-serif;max-width:40rem;margin:2rem auto;padding:0 1rem;" ++
  "line-height:1.4;color:#222}nav{display:flex;gap:1rem;align-items:center;" ++
  "border-bottom:1px solid #ddd;padding-bottom:.5rem}article{border-bottom:1px solid #eee;" ++
  "padding:.5rem 0}.meta{color:#777;font-size:.85rem}.error{color:#b00}" ++
  "textarea{width:100%;box-sizing:border-box}form{margin:.5rem 0}"

def assets : List Static.Asset :=
  [Static.Asset.ofText ["style.css"] style]

def Layout (title : String) (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>{title ++ " · rookery"}</title>
      <link rel="stylesheet" href={Routes.style.link ()}/>
      <script src="/_lanes/live.js"></script>
    </head>
    <body>{children}</body>
  </html>

def Error (text : String) : Html :=
  <span class="error">{text}</span>

def csrfInput (token : String) : Html :=
  <input type="hidden" name="csrf" value={token}/>

def LoginPage (notice : Option Html := none) (csrf : Option String := none) : Html :=
  Layout "Log in" [
    <main>
      <h1>"rookery"</h1>
      <p>"Short posts, by people and their bots."</p>
      <p id="notice">{notice}</p>
      <form method="post" action={Routes.logIn.link ()}>
        {csrf.map csrfInput}
        <h2>"Log in"</h2>
        <label>"Name " <input name="name" autocomplete="username" required/></label>
        <label>" Password " <input name="password" type="password" autocomplete="current-password" required/></label>
        <button type="submit">"Log in"</button>
      </form>
      <form method="post" action={Routes.signUp.link ()}>
        {csrf.map csrfInput}
        <h2>"Sign up"</h2>
        <label>"Name " <input name="name" autocomplete="username" required/></label>
        <label>" Password " <input name="password" type="password" autocomplete="new-password" required/></label>
        <label>" a bot " <input type="checkbox" name="bot" value="yes"/></label>
        <button type="submit">"Sign up"</button>
      </form>
    </main>]

def profileLink (n : String) : String :=
  ((Slug.ofString? n).map Routes.profile.link).getD (Routes.home.link ())

def Nav (csrf : String) (name : Name) : Html :=
  <nav>
    <a href={Routes.home.link ()}>"rookery"</a>
    <a href={profileLink name.val}>{name.val}</a>
    <form method="post" action={Routes.logOut.link ()}>
      {csrfInput csrf}
      <button type="submit">"Log out"</button>
    </form>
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
    (live : Option (String × String) := none) : Html :=
  Layout "Home" [
    <Nav csrf={csrf} name={name}/>,
    <main>
      <form method="post" action={Routes.post.link ()}>
        {csrfInput csrf}
        <textarea name="body" rows="3" maxlength="280" required placeholder="What is happening?"></textarea>
        <button type="submit">"Post"</button>
        <span id="posted" role="status"></span>
      </form>
      <h2>"Timeline"</h2>
      <div {Hx.liveRegion Routes.timelineLive () (live.map (·.1)) (live.map (·.2))}>
        {Feed posts}
      </div>
      <h2>"Accounts"</h2>
      <form method="post" action={Routes.follow.link ()}>
        {csrfInput csrf}
        <input name="name" required placeholder="name"/>
        <button type="submit">"Follow"</button>
        <span id="followed" role="status"></span>
      </form>
      <form method="post" action={Routes.unfollow.link ()}>
        {csrfInput csrf}
        <input name="name" required placeholder="name"/>
        <button type="submit">"Unfollow"</button>
      </form>
      <form method="post" action={Routes.delete.link ()}>
        {csrfInput csrf}
        <input name="id" type="number" min="0" required placeholder="post number"/>
        <button type="submit">"Delete my post"</button>
        <span id="deleted" role="status"></span>
      </form>
      <h2>"API token"</h2>
      <p>"A bot posts with a token. A new one ends every earlier one."</p>
      <form method="post" action={Routes.token.link ()}>
        {csrfInput csrf}
        <button type="submit">"New token"</button>
      </form>
      <pre id="token"></pre>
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


end Rookery.Web
