import Rookery.Web.Auth

/-! # Rookery's pages: log-in and sign-up, the home timeline (a `<Live>` region), profiles, and
the stylesheet. A refused form is shown again with why beside its field (`Form.fieldError`). -/

namespace Rookery.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-- A field of rookery's forms, by which a refusal names what it is about (`Refusal`), and which
the bots' bodies name as well (`seq`, and `token` for the header). -/
inductive Field where
  | name
  | password
  | body
  | id
  | seq
  | token
  deriving DecidableEq, Repr

/-- The field's name in a form and in its data (`Form.Data`). -/
def Field.key : Field → String
  | .name => "name"
  | .password => "password"
  | .body => "body"
  | .id => "id"
  | .seq => "seq"
  | .token => "token"

/-- The stylesheet, embedded at build time and served with an `ETag`. -/
def stylesheet : Static.Asset :=
  Static.Asset.ofText ["style.css"] (include_str "../../assets/style.css")

/-- The document around a page's `children`. -/
def Layout (title : String) (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>{title ++ " · rookery"}</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body>{children}</body>
  </html>

/-- The page's notice, which a screen reader reads out when it changes. -/
def noticeId : Html.Id := .lit "notice"

/-- The timeline: the live region of the home page. -/
def timelineId : Html.Id := .lit "timeline"

/-- The post numbered `id`: `post-<id>`. -/
def postId (id : Int64) : Html.Id := (Html.Id.lit "post").index id.toInt

/-- What the last form did, shown once (`Flash`): none when there is nothing to say. -/
def Notice (text? : Option String) : Html :=
  match text? with
  | none => Html.empty
  | some msg => <p id={noticeId} role="status">{msg}</p>

/-- A form with no submission yet. -/
def blank : Form.Data := .ofFields []

/-- The log-in and sign-up page. Each form shows its own refused submission (`logIn`, `signUp`):
the name given again, and why beside the field. `csrf` is the form token of the session the
request's cookie names, when it names one, under the sub-router's names (`Http.Ctx.csrf`); with
none (`.originOnly`) the forms are checked by their origin. -/
def LoginPage (csrf : Form.Csrf) (notice : Option String := none)
    (logIn : Form.Data := blank) (signUp : Form.Data := blank) : Html :=
  Layout "Log in" [
    <main class="entry">
      <h1>"rookery"</h1>
      <p class="lede">"Short posts, by people and their bots."</p>
      {Notice notice}
      <Form route={Routes.logIn} csrf={csrf}>
        <h2>"Log in"</h2>
        <label>"Name" <input name={Field.name.key} value={logIn.value Field.name.key} maxlength={toString Name.max} autocomplete="username" required/></label>
        {Form.fieldError logIn Field.name.key}
        <label>"Password" <input name={Field.password.key} type="password" autocomplete="current-password" required/></label>
        {Form.fieldError logIn Field.password.key}
        <button type="submit">"Log in"</button>
      </Form>
      <Form route={Routes.signUp} csrf={csrf}>
        <h2>"New here? Sign up"</h2>
        <label>"Name" <input name={Field.name.key} value={signUp.value Field.name.key} maxlength={toString Name.max} autocomplete="username" required/></label>
        {Form.fieldError signUp Field.name.key}
        <label>"Password" <input name={Field.password.key} type="password" autocomplete="new-password" required/></label>
        {Form.fieldError signUp Field.password.key}
        <label class="check"><input type="checkbox" name="bot" value="yes"/>"This account is a bot"</label>
        <button type="submit">"Sign up"</button>
      </Form>
    </main>]

/-- The link to the profile of the member named `n`. -/
def profileLink (n : Name) : String := Routes.profile.link n

/-- A member's initial, as their picture. -/
def Avatar (name : String) : Html :=
  <span class="avatar" aria-hidden="true">{(name.take 1).toString.toUpper}</span>

/-- Who is looking at a page while logged in: their name, and their session's form token. -/
structure Viewer where
  csrf : Form.Csrf
  name : Name
  kind : Kind

/-- What a viewer can do to a post: delete it when it is theirs, else stop following its author. -/
def PostAction (viewer : Viewer) (q : Post) : Html :=
  if q.author == viewer.name then
    <Form route={Routes.delete} csrf={viewer.csrf}>
      <input type="hidden" name={Field.id.key} value={toString q.id.toInt}/>
      <button type="submit">"Delete"</button>
    </Form>
  else
    <Form route={Routes.unfollow} csrf={viewer.csrf}>
      <input type="hidden" name={Field.name.key} value={q.author.val}/>
      <button type="submit">"Unfollow"</button>
    </Form>

/-- Posts, newest first, each with what `viewer` can do to it when someone is logged in. -/
def Feed (posts : List Post) (viewer : Option Viewer := none) : Html :=
  if posts.isEmpty then <p class="empty">"No posts yet."</p>
  else
    <div class="feed">
      {posts.map fun q =>
        <article id={postId q.id}>
          <Avatar name={q.author.val}/>
          <div class="post">
            <a class="author" href={profileLink q.author}>{q.author.val}</a>
            <p>{q.body.val}</p>
          </div>
          {viewer.map (PostAction · q)}
        </article>}
    </div>

/-- The link to the page of older posts, when there is one. -/
def OlderLink (older : Option String) : Html :=
  match older with
  | some href => <a class="older" href={href}>"Older posts"</a>
  | none => Html.empty

/-- The links every page has, and the viewer's account when someone is logged in. -/
def Sidebar (viewer : Option Viewer) : Html :=
  <nav>
    <a class="brand" href={Routes.home.link ()}>"rookery"</a>
    <a href={Routes.home.link ()}>"Home"</a>
    {match viewer with
     | some v =>
       <>
         <a href={profileLink v.name}>"Profile"</a>
         <div class="account">
           <Avatar name={v.name.val}/>
           <span>{v.name.val}</span>
           <Form route={Routes.logOut} csrf={v.csrf}>
             <button type="submit">"Log out"</button>
           </Form>
         </div>
       </>
     | none => <a href={Routes.login.link ()}>"Log in"</a>}
  </nav>

/-- To a bot's account, the button that makes its API token; a person's account takes none. -/
def BotToken (viewer : Viewer) : Html :=
  match viewer.kind with
  | .person => Html.empty
  | .bot =>
    <>
      <h2>"API token"</h2>
      <p>"This bot posts with a token. A new one ends every earlier one."</p>
      <Form route={Routes.token} csrf={viewer.csrf}>
        <button type="submit">"New token"</button>
      </Form>
    </>

/-- The home page of `viewer`. Its timeline is a region live on the page itself when `live` is
given, so a page of older posts (`?before_s=…&before_id=…`) stays that page when it refreshes,
and `older` links the page after it from inside the region. A refused form (`refused`) is shown
again on a page that is not live, with why beside its field: the post's text, the name to follow,
or the post to delete. -/
def HomePage (viewer : Viewer) (posts : List Post) (live : Option LiveToken)
    (notice : Option String := none) (older : Option String := none)
    (refused : Form.Data := blank) : Html :=
  let feed := <>{Form.fieldError refused Field.id.key}{Feed posts (some viewer)}{OlderLink older}</>
  Layout "Home" [
    <Sidebar viewer={some viewer}/>,
    <main>
      {Notice notice}
      <Form route={Routes.post} csrf={viewer.csrf}>
        <textarea name={Field.body.key} rows="3" maxlength={toString Body.max} required placeholder="What is happening?" aria-label="Post">{refused.value Field.body.key}</textarea>
        {Form.fieldError refused Field.body.key}
        <button type="submit">"Post"</button>
      </Form>
      {match live with
       | some token => <Live of={token} id={timelineId}>{feed}</Live>
       | none => <div id={timelineId}>{feed}</div>}
    </main>,
    <aside>
      <h2>"Follow or unfollow"</h2>
      <Form route={Routes.follow} csrf={viewer.csrf}>
        <input name={Field.name.key} value={refused.value Field.name.key} maxlength={toString Name.max} required placeholder="Their name" aria-label="Name"/>
        {Form.fieldError refused Field.name.key}
        <button type="submit">"Follow"</button>
        <button type="submit" formaction={Routes.unfollow.link ()}>"Unfollow"</button>
      </Form>
      {BotToken viewer}
    </aside>]

/-- What the button on a profile does for its viewer. -/
inductive FollowChange where
  | follow
  | unfollow

/-- The route the button posts to. -/
def FollowChange.route : FollowChange → Route Unit
  | .follow => Routes.follow
  | .unfollow => Routes.unfollow

/-- The button's label. -/
def FollowChange.label : FollowChange → String
  | .follow => "Follow"
  | .unfollow => "Unfollow"

/-- The button that follows `whom`, or unfollows them. -/
def FollowButton (viewer : Viewer) (whom : Name) (change : FollowChange) : Html :=
  <Form route={change.route} csrf={viewer.csrf}>
    <input type="hidden" name={Field.name.key} value={whom.val}/>
    <button type="submit">{change.label}</button>
  </Form>

/-- The profile of `whom` and a page of their posts. A viewer sees the button that changes
whether they follow `whom` (`change`), and on their own profile a delete button on each post; a
follow or unfollow goes here, with its notice. -/
def ProfilePage (whom : Name) (posts : List Post) (viewer : Option Viewer := none)
    (change : FollowChange := .follow) (older : Option String := none)
    (notice : Option String := none) : Html :=
  let own := viewer.filter (·.name == whom)
  Layout whom.val [
    <Sidebar viewer={viewer}/>,
    <main>
      {Notice notice}
      <header class="profile">
        <Avatar name={whom.val}/>
        <h1>{whom.val}</h1>
        {if own.isSome then none else viewer.map (FollowButton · whom change)}
      </header>
      {Feed posts own}
      {OlderLink older}
    </main>]

/-- The page of a profile no account has. -/
def NoAccountPage (whom : Name) (viewer : Option Viewer := none) : Html :=
  Layout whom.val [
    <Sidebar viewer={viewer}/>,
    <main>
      <h1>{whom.val}</h1>
      <p class="empty">"No such account."</p>
    </main>]

/-- A page that says `text` once, for a notice too long for its cookie (`Flash`). -/
def NoticePage (viewer : Option Viewer) (text : String) : Html :=
  Layout "Done" [
    <Sidebar viewer={viewer}/>,
    <main>{Notice (some text)}</main>]

/-- A page as a response, the same to everyone who asks it; the router's policy adds the security
headers. -/
def page (html : Html) (status : Nat := 200) : Http.Response :=
  Http.Response.html html.document status

/-- A page of what one browser may see (a member's name, a form token, or a notice to it), which
no cache keeps. -/
def ownPage (html : Html) (status : Nat := 200) : Http.Response :=
  (page html status).noStore

end Rookery.Web
