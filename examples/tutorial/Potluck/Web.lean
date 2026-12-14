import Lanes
import Potluck.Domain

/-!
# Potluck on the web

The routes (`Routes`), the views, the handlers and the router (`router`) of `potluck`: a page
whose guest list is a live region (`<Live>`) that refreshes when someone signs up, and a `<Form>`
to sign up. Serving them is `App.run`'s (`Main.lean`).
-/

namespace Potluck.Web

open Lanes
open scoped Lanes.Html

namespace Routes

/-- `GET /`: the page. -/
def home : Http.Route Unit := .get .root
/-- `POST /sign-up`: sign a guest up. -/
def signUp : Http.Route Unit := .post (.seg "sign-up")

end Routes

/-- The page's stylesheet, `assets/style.css`, served from the router. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- The guest list: the live region of the page. -/
def guestsId : Html.Id := .lit "guests"

/-- Why a field's text is refused, as the form shows it beside the field. -/
def ShortError.message : ShortError → String
  | .empty => "Write something here."
  | .tooLong => s!"At most {Short.max} characters."

/-- Why a sign-up is refused, as the form shows it beside the name. -/
def PotluckError.message : PotluckError → String
  | .full seats => s!"All {seats.val} seats are taken."

/-- The field `field` parsed to a short text; when it is not one, the error is kept beside it. -/
def shortField (field : String) : Form.Parser Short :=
  Form.parse field (fun s => (Short.parse s).mapError ShortError.message)
    (ShortError.message .empty)

/-- The form's fields as a guest. Both are parsed, so a submit with two bad fields hears of both. -/
def guestForm : Form.Parser Guest :=
  (fun name dish => { name, dish }) <$> shortField "name" <*> shortField "dish"

/-- The guests, each an item. -/
def GuestsView (guests : List Guest) : Html :=
  Html.fragment (guests.map fun g => <li>{s!"{g.name.val} brings {g.dish.val}"}</li>)

/-- The form to sign up, with the values and the errors of a refused submit when there is one. -/
def SignUpForm (data : Form.Data := .ofFields []) : Html :=
  <Form route={Routes.signUp} csrf={.originOnly}>
    <label>"Name " <input name="name" value={data.value "name"}/></label>
    {Form.fieldError data "name"}
    <label>"Dish " <input name="dish" value={data.value "dish"}/></label>
    {Form.fieldError data "dish"}
    <button type="submit">"Sign up"</button>
  </Form>

/-- The page around `guests`, the element that lists them, and `form`. -/
def Page (guests : Html) (form : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"potluck"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body>
      <h1>"potluck"</h1>
      <main>
        {guests}
        {form}
      </main>
    </body>
  </html>

/-- The page, its guest list read live: when someone signs up, `live.js` fetches this page again
and shows the list it reads. -/
def home (config : Config) (request : Http.Request) :
    Http.ReadHandlerM PotluckDb PotluckError Http.Response :=
  Http.HandlerM.liveTotal request (guestList config) fun guests live =>
    return .html (Page <Live of={live} id={guestsId} tag="ul">{GuestsView guests}</Live>
      SignUpForm).document

/-- The page answering a refused submit: the form `data`, each error beside its field, `422`. Its
list is not live: a live region watches its request's route, and this one is a post. -/
def refuse (config : Config) (data : Form.Data) :
    Http.HandlerM PotluckDb PotluckError Cmd Http.Response := do
  let guests ← Http.HandlerM.total (guestList config)
  return .html (Page <ul id={guestsId}>{GuestsView guests}</ul> (SignUpForm data)).document 422

/-- What a sign-up answers. Done: a `303` back to the live page, so reloading it does not post
again. Refused, every seat taken: the form again, why beside the name (`422`). -/
def answer (config : Config) (request : Http.Request) :
    Except PotluckError Guest → Http.HandlerM PotluckDb PotluckError Cmd Http.Response
  | .ok _ => return Http.Response.redirectFor request Routes.home ()
  | .error e => refuse config ((Form.Data.ofRequest request).addError "name" (PotluckError.message e))

/-- Sign up the guest the form gives (`guestForm`), or answer the form with its errors (`422`). -/
def signUp (config : Config) (request : Http.Request) :
    Http.HandlerM PotluckDb PotluckError Cmd Http.Response := do
  match Form.run guestForm request with
  | .error data => refuse config data
  | .ok guest => answer config request (← Http.HandlerM.cmd (Cmd.signUp guest))

/-- The router's type: what its handlers read and write, and how they abort. -/
abbrev Router :=
  Http.Router PotluckDb PotluckError Cmd

/-- The one group of routes, each checked against `origin` before it writes. Its name is its
identity in the router. -/
def subRouter (config : Config) (origin : String) : Http.SubRouter PotluckDb PotluckError Cmd where
  name := "potluck"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home config r.request,
    .write "signUp" Routes.signUp .anon fun r => signUp config r.request,
    .static "assets" [stylesheet]
  ]

/-- The application's router for the public origin `origin`. -/
def router (config : Config) (origin : String) : Router :=
  Http.Router.of [(subRouter config origin).mount]

end Potluck.Web
