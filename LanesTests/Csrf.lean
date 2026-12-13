/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing

/-!
What the default CSRF check (`Http.defaultCheckCsrf`) answers to a write, in `Http.Loopback`: a
form post and an htmx request under a cookie session, a write with no session, and a bearer token;
and what a view can render to carry the token.
-/

namespace LanesTests.Csrf

open Lanes Lanes.Http
open scoped Lanes.Html

def keys : Auth.Keys := .of (.of "csrf-test-secret-key-0123456789ab".toUTF8)
def origin : String := "http://csrf.test"

namespace Routes
def save : Route Unit Unit := .post (.seg "save")
def remove : Route Nat Unit := .delete ("items" /> .nat)
def hello : Route Unit Unit := .post (.seg "hello")
end Routes

/-- A session is the cookie `sid`, whose value is the user and the key its token is bound to; a
bearer token is a session with no cookie. -/
def scheme : AuthScheme Unit String where
  verify _ req :=
    match req.cookie? "sid", req.header? "authorization" with
    | some user, _ => some { cred := user, source := .cookie user }
    | none, some "Bearer bot" => some { cred := "bot", source := .header }
    | none, _ => none
  keys := some keys
  origin := some origin

def router : Router Unit String Db.NoCmd :=
  let sub : SubRouter Unit String Db.NoCmd String Unit := {
    name := "forms"
    auth := scheme
    endpoints := [
      .write "save" Routes.save .required none fun () () _ me => return .text s!"saved by {me.user}",
      .write "remove" Routes.remove .required none fun n () _ _ => return .text s!"removed {n}",
      .write "hello" Routes.hello .anon none fun () () _ () => return .text "hello" ] }
  Router.of [sub.mount]

def token : String := Auth.formToken keys "ada"

def send (request : Request) : Nat :=
  ((Loopback.ofUnit router).send request).2.status

def cookie : String × String := ("cookie", "sid=ada")
def sameOrigin : String × String := ("origin", origin)
def urlencoded : String × String := ("content-type", "application/x-www-form-urlencoded")

/-- `POST /save` with a form body of `fields`. -/
def post (fields : List (String × String)) (headers : List (String × String)) : Nat :=
  send { method := .post, path := ["save"], headers := urlencoded :: headers
         body := (encodeForm fields).toUTF8 }

def sessionTests : List (String × Bool) :=
  [ ("csrf, cookie session: a form post with the token field and the site's Origin is accepted",
      post [("csrf", token)] [cookie, sameOrigin] == 200),
    ("csrf, cookie session: the same post without the token is refused 403",
      post [] [cookie, sameOrigin] == 403),
    ("csrf, cookie session: an htmx request (HX-Request, the site's Origin) without the token is refused 403, \
      and Sec-Fetch-Site same-origin does not stand in for it",
      post [] [cookie, sameOrigin, ("hx-request", "true")] == 403
        && post [] [cookie, sameOrigin, ("hx-request", "true"), ("sec-fetch-site", "same-origin")] == 403),
    ("csrf, cookie session: the token in the X-CSRF-Token header is accepted, with a form body or a JSON one",
      post [] [cookie, sameOrigin, ("hx-request", "true"), ("x-csrf-token", token)] == 200
        && send { method := .post, path := ["save"], body := "{}".toUTF8
                  headers := [("content-type", "application/json"), cookie, sameOrigin,
                    ("x-csrf-token", token)] } == 200),
    ("csrf, cookie session: the header is read before the field, so a wrong header refuses a right field",
      post [("csrf", token)] [cookie, sameOrigin, ("x-csrf-token", "wrong")] == 403),
    ("csrf, cookie session: a token bound to another session is refused",
      post [("csrf", Auth.formToken keys "bob")] [cookie, sameOrigin] == 403),
    ("csrf, cookie session: the token from another origin is refused, and with neither Origin nor Sec-Fetch-Site",
      post [("csrf", token)] [cookie, ("origin", "http://evil.test")] == 403
        && post [("csrf", token)] [cookie] == 403
        && post [("csrf", token)] [cookie, sameOrigin, ("sec-fetch-site", "cross-site")] == 403),
    ("csrf, cookie session: Sec-Fetch-Site same-origin with no Origin header passes the origin check",
      post [("csrf", token)] [cookie, ("sec-fetch-site", "same-origin")] == 200),
    ("csrf, cookie session: the token in a JSON body's field is not read",
      send { method := .post, path := ["save"], body := s!"\{\"csrf\":\"{token}\"}".toUTF8
             headers := [("content-type", "application/json"), cookie, sameOrigin] } == 403) ]

def deleteTests : List (String × Bool) :=
  let delete (headers : List (String × String)) (query : List (String × String) := [])
      (body : String := "") : Nat :=
    send { method := .delete, path := ["items", "7"], query, headers, body := body.toUTF8 }
  [ ("csrf, DELETE: the token in the query string, where htmx 2 puts a DELETE's values, is not read",
      delete [cookie, sameOrigin, ("hx-request", "true")] [("csrf", token)] == 403),
    ("csrf, DELETE: the token in the X-CSRF-Token header is accepted, and so is one in a form body",
      delete [cookie, sameOrigin, ("hx-request", "true"), ("x-csrf-token", token)] == 200
        && delete [cookie, sameOrigin, urlencoded] [] (encodeForm [("csrf", token)]) == 200),
    ("csrf, DELETE: a plain form's POST with _method=DELETE and the token field is accepted, and refused without the token",
      send { method := .post, path := ["items", "7"], headers := [urlencoded, cookie, sameOrigin]
             body := (encodeForm [("_method", "DELETE"), ("csrf", token)]).toUTF8 } == 200
        && send { method := .post, path := ["items", "7"], headers := [urlencoded, cookie, sameOrigin]
                  body := (encodeForm [("_method", "DELETE")]).toUTF8 } == 403) ]

def otherTests : List (String × Bool) :=
  let hello (headers : List (String × String)) : Nat :=
    send { method := .post, path := ["hello"], headers }
  [ ("csrf, no session: a write needs the site's Origin (or Sec-Fetch-Site) and no token",
      hello [sameOrigin] == 200 && hello [sameOrigin, ("hx-request", "true")] == 200
        && hello [("sec-fetch-site", "same-origin")] == 200
        && hello [] == 403 && hello [("origin", "http://evil.test")] == 403),
    ("csrf, bearer token: a write needs neither an Origin nor a token",
      send { method := .post, path := ["save"], headers := [("authorization", "Bearer bot")] } == 200) ]

/-- What a view can render to send the token with an htmx request. -/
def viewTests : List (String × Bool) :=
  -- The template macro refuses both attributes at compile time; built by hand, they are dropped.
  let button (attr value : String) : Html :=
    .element "button" (Hx.request Routes.save () ++ [⟨attr, some value⟩]) [.text "Save"]
  let headers := button "hx-headers" s!"\{\"X-CSRF-Token\":\"{token}\"}"
  let vals := button "hx-vals" s!"\{\"csrf\":\"{token}\"}"
  let form := Form.form Routes.save () (csrf := some "tok") (htmx := true)
    (children := [<button type="submit">"Save"</button>])
  let bare := Form.form Routes.save () (htmx := true)
  [ ("csrf, views: hx-headers and hx-vals are not rendered, so an htmx element cannot carry the token in either",
      headers.render == "<button hx-post=\"/save\">Save</button>"
        && vals.render == "<button hx-post=\"/save\">Save</button>"),
    ("csrf, views: Form.form with htmx renders the token as a hidden field when given one, and nothing when not",
      form.render == "<form hx-post=\"/save\"><input type=\"hidden\" name=\"csrf\" value=\"tok\">\
        <button type=\"submit\">Save</button></form>"
        && bare.render == "<form hx-post=\"/save\"></form>") ]

def tests : List (String × Bool) := sessionTests ++ deleteTests ++ otherTests ++ viewTests

end LanesTests.Csrf
