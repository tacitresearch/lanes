/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing

/-!
What the default CSRF check (`Http.defaultCheckCsrf`) answers to a write, in `Http.Loopback`: a
form post and an htmx request under a cookie session, a write with no session, and a bearer token;
and what a view renders to carry the token: `Form`, which does not compile for a route that is not
`GET` unless it says how its submit passes the check, and `Hx.Head`, whose token `Hx.script` sends
with a page's htmx requests.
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
def page : Route Unit Unit := .get (.seg "page")
def find : Route Unit Unit := .get (.seg "find")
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

/-- A page of a session, with a form, an htmx form and an htmx button that is in no form. -/
def Page (csrf : Form.Csrf) : Html :=
  <html lang="en">
    <head><title>"forms"</title><Hx.Head csrf={csrf}/></head>
    <body>
      <Form route={Routes.save} csrf={csrf}><button type="submit">"Save"</button></Form>
      <Form route={Routes.remove} path={7} csrf={csrf} htmx><button type="submit">"Remove"</button></Form>
      <button {Hx.request Routes.remove 7}>"Remove"</button>
    </body>
  </html>

/-- The forms of a session's page, under `auth`: the page takes its token's field and header from
the handler's `r.csrf`, which the sub-router fills from `auth`. -/
def router (auth : AuthScheme Unit String := scheme) : Router Unit String Db.NoCmd :=
  let sub : SubRouter Unit String Db.NoCmd String Unit := {
    name := "forms"
    auth
    endpoints := [
      .read "page" Routes.page .required fun r =>
        return Response.html (Page (.token r.me.csrfToken r.csrf)).document,
      .static "htmx" [Hx.script],
      .write "save" Routes.save .required fun r => return Response.text s!"saved by {r.me.user}",
      .write "remove" Routes.remove .required fun r => return Response.text s!"removed {r.captures}",
      .write "hello" Routes.hello .anon fun _ => return Response.text "hello" ] }
  Router.of [sub.mount]

def token : String := Auth.formToken keys "ada"

def send (request : Request) : Nat :=
  ((Loopback.ofUnit (router)).send request).2.status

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
  [ ("csrf, views: hx-headers and hx-vals are not rendered, so an htmx element cannot carry the token in either",
      headers.render == "<button hx-post=\"/save\">Save</button>"
        && vals.render == "<button hx-post=\"/save\">Save</button>") ]

/-- error: could not synthesize default value for parameter 'csrf' using tactics
---
error: this form needs `csrf={.token t r.csrf}`, or `csrf={.originOnly}` where no session is checked: its route is not GET, or `decide` does not show that it is
⊢ Form.Csrf.For Routes.save -/
#guard_msgs in
example : Html := <Form route={Routes.save}><button type="submit">"Save"</button></Form>

/-- error: could not synthesize default value for parameter 'csrf' using tactics
---
error: this form needs `csrf={.token t r.csrf}`, or `csrf={.originOnly}` where no session is checked: its route is not GET, or `decide` does not show that it is
⊢ Form.Csrf.For Routes.remove -/
#guard_msgs in
example : Html := <Form route={Routes.remove} path={7} htmx/>

/-- A `GET` form takes no `csrf`. -/
example : Html := <Form route={Routes.find}/>

def occurrences (haystack needle : String) : Nat := (haystack.splitOn needle).length - 1

def formTests : List (String × Bool) :=
  let hiddenField := "<input type=\"hidden\" name=\"csrf\" value=\"tok\">"
  let plain : Html := <Form route={Routes.save} csrf={.token "tok" {}}><button type="submit">"Save"</button></Form>
  let viaHtmx : Html := <Form route={Routes.save} csrf={.token "tok" {}} htmx {Hx.target (.id (.lit "out"))}/>
  let noSession : Html := <Form route={Routes.save} csrf={.originOnly}/>
  let search : Html := <Form route={Routes.find}><input name="q"/></Form>
  let searchGiven : Html := <Form route={Routes.find} csrf={.token "tok" {}} htmx/>
  let remove : Html := <Form route={Routes.remove} path={7} csrf={.token "tok" {}}/>
  let removeHtmx : Html := <Form route={Routes.remove} path={7} csrf={.token "tok" {}} htmx/>
  [ ("csrf, Form: a token renders the hidden field once, before the children",
      plain.render == s!"<form method=\"post\" action=\"/save\" data-lanes-csrf-field=\"csrf\">{hiddenField}<button type=\"submit\">Save</button></form>"
        && occurrences plain.render "name=\"csrf\"" == 1),
    ("csrf, Form: with htmx a POST is the plain form with hx-post, so it submits where the script did not load",
      viaHtmx.render == s!"<form method=\"post\" action=\"/save\" hx-post=\"/save\" \
        data-lanes-csrf-field=\"csrf\" hx-target=\"#out\">{hiddenField}</form>"
        && occurrences viaHtmx.render "name=\"csrf\"" == 1),
    ("csrf, Form: originOnly renders no field",
      noSession.render == "<form method=\"post\" action=\"/save\"></form>"),
    ("csrf, Form: a GET form takes no csrf and renders none, also when given a token",
      search.render == "<form method=\"get\" action=\"/find\"><input name=\"q\"></form>"
        && searchGiven.render == "<form method=\"get\" action=\"/find\" hx-get=\"/find\"></form>"),
    ("csrf, Form: a plain DELETE form posts with _method and the token field; an htmx DELETE is that form \
      with hx-delete, and hx-params keeps both fields out of the URL htmx sends",
      remove.render == s!"<form method=\"post\" action=\"/items/7\" data-lanes-csrf-field=\"csrf\">{hiddenField}\
        <input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && removeHtmx.render == s!"<form method=\"post\" action=\"/items/7\" hx-delete=\"/items/7\" \
          hx-params=\"not csrf,_method\" data-lanes-csrf-field=\"csrf\">{hiddenField}<input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && (Form Routes.remove 7 (csrf := .originOnly) (htmx := true) (methodField := "m")).render
          == "<form method=\"post\" action=\"/items/7\" hx-delete=\"/items/7\" hx-params=\"not m\">\
            <input type=\"hidden\" name=\"m\" value=\"DELETE\"></form>"),
    ("csrf, Form: a form with a token names its field for Hx.script, a field of another name included, \
      and the script reads the field the form names",
      (Form Routes.remove 7 (csrf := .token "tok" { field := "token" }) (htmx := true)).render
          == "<form method=\"post\" action=\"/items/7\" hx-delete=\"/items/7\" \
            hx-params=\"not token,_method\" data-lanes-csrf-field=\"token\">\
            <input type=\"hidden\" name=\"token\" value=\"tok\">\
            <input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && occurrences ((String.fromUTF8? Hx.script.body).getD "") "getAttribute('data-lanes-csrf-field') || 'csrf'" == 1),
    ("csrf, Form: a sub-router's own header name is rendered for Hx.script beside the field, and the default one is not",
      (Form Routes.save (csrf := .token "tok" { header := "X-XSRF-Token" })).render
          == "<form method=\"post\" action=\"/save\" data-lanes-csrf-field=\"csrf\" \
            data-lanes-csrf-header=\"X-XSRF-Token\"><input type=\"hidden\" name=\"csrf\" value=\"tok\"></form>"
        && (Form Routes.save (csrf := .token "tok" { header := "X-CSRF-Token" })).render
          == "<form method=\"post\" action=\"/save\" data-lanes-csrf-field=\"csrf\">\
            <input type=\"hidden\" name=\"csrf\" value=\"tok\"></form>"
        && occurrences ((String.fromUTF8? Hx.script.body).getD "") "form.getAttribute('data-lanes-csrf-header')" == 1),
    ("csrf, Hx.Head: a token renders the meta tag Hx.script reads, and originOnly renders the script alone",
      (Hx.Head (.token "tok" {})).render
          == "<meta name=\"csrf-token\" content=\"tok\"><script src=\"/_lanes/htmx.js\" defer=\"defer\"></script>"
        && (Hx.Head .originOnly).render == "<script src=\"/_lanes/htmx.js\" defer=\"defer\"></script>"),
    ("csrf, Hx.Head: a sub-router's own header name is rendered for Hx.script, and the default one is not",
      (Hx.Head (.token "tok" { header := "X-XSRF-Token" })).render.startsWith
          "<meta name=\"csrf-token\" content=\"tok\" data-header=\"X-XSRF-Token\">"
        && (Hx.Head (.token "tok" { header := "X-CSRF-Token" })).render.startsWith
          "<meta name=\"csrf-token\" content=\"tok\"><script") ]

/-- A session's page end to end: what it renders is what the check accepts. The header is set by
`Hx.script` in a browser; here the test sets it to the meta tag's content, as the script does. -/
def pageTests : List (String × Bool) :=
  let lb := Loopback.ofUnit (router)
  let (lb, page) := lb.send { method := .get, path := ["page"], headers := [cookie] }
  let html := (String.fromUTF8? page.body).getD ""
  let between (start stop : String) : String :=
    match html.splitOn start with
    | _ :: rest :: _ => (rest.splitOn stop).headD ""
    | _ => ""
  let metaToken := between "<meta name=\"csrf-token\" content=\"" "\""
  let field := between "name=\"csrf\" value=\"" "\""
  let status (request : Request) : Nat := (lb.send request).2.status
  let htmx (extra : List (String × String)) : List (String × String) :=
    [cookie, sameOrigin, ("hx-request", "true")] ++ extra
  let (_, script) := lb.send { method := .get, path := ["_lanes", "htmx.js"] }
  let js := (String.fromUTF8? script.body).getD ""
  [ ("csrf, page: a session's page renders its token in the meta tag and in the field of each form",
      page.status == 200 && metaToken == token && field == token
        && occurrences html "name=\"csrf\"" == 2 && occurrences html token == 3),
    ("csrf, page: an htmx POST with the meta tag's token in X-CSRF-Token is accepted, and without it refused",
      status { method := .post, path := ["save"], headers := htmx [("x-csrf-token", metaToken)] } == 200
        && status { method := .post, path := ["save"], headers := htmx [] } == 403),
    ("csrf, page: an htmx DELETE with the meta tag's token in X-CSRF-Token is accepted, and without it refused",
      status { method := .delete, path := ["items", "7"], headers := htmx [("x-csrf-token", metaToken)] } == 200
        && status { method := .delete, path := ["items", "7"], headers := htmx [] } == 403),
    ("csrf, page: the plain form's submit with its field is accepted, and so is the htmx DELETE form's \
      where the script did not load: a POST with _method and the field",
      status { method := .post, path := ["save"], headers := [urlencoded, cookie, sameOrigin]
               body := (encodeForm [("csrf", field)]).toUTF8 } == 200
        && status { method := .post, path := ["items", "7"], headers := [urlencoded, cookie, sameOrigin]
                    body := (encodeForm [("csrf", field), ("_method", "DELETE")]).toUTF8 } == 200),
    ("csrf, page: Hx.script is htmx followed by the lines that turn evaluation and script tags off, \
      swap a 422 in, and send the token of the meta tag, or else of the field the form names, in X-CSRF-Token \
      or the header the tag names",
      script.status == 200 && script.header? "content-type" == some "text/javascript; charset=utf-8"
        && js.startsWith "var htmx=function()"
        && occurrences js "htmx:configRequest" ≥ 2
        && occurrences js "meta[name=\"csrf-token\"]" == 1
        && occurrences js "htmx.config.allowEval = false;" == 1
        && occurrences js "htmx.config.responseHandling.unshift({ code: '422', swap: true });" == 1
        && occurrences js "htmx.config.allowScriptTags = false;" == 1
        && occurrences js "var name = form && (form.getAttribute('data-lanes-csrf-field') || 'csrf');" == 1
        && occurrences js "var field = name && form.elements.namedItem(name);" == 1
        && occurrences js "var token = meta ? meta.content : field && field.value;" == 1
        && occurrences js "var header = meta ? meta.getAttribute('data-header') : form && form.getAttribute('data-lanes-csrf-header');" == 1
        && occurrences js "if (token) event.detail.headers[header || 'X-CSRF-Token'] = token;" == 1) ]

/-- A sub-router that reads the token from a field and a header of its own: its page names neither,
and gets both from the handler's `r.csrf`. What `Hx.script` sends, read from the page as the script
reads it, passes the check; the default names do not. -/
def ownNamesTests : List (String × Bool) :=
  let lb := Loopback.ofUnit (router { scheme with csrf := { field := "_token", header := "X-XSRF-Token" } })
  let (lb, page) := lb.send { method := .get, path := ["page"], headers := [cookie] }
  let html := (String.fromUTF8? page.body).getD ""
  let between (text start stop : String) : String :=
    match text.splitOn start with
    | _ :: rest :: _ => (rest.splitOn stop).headD ""
    | _ => ""
  let metaTag := between html "<meta name=\"csrf-token\"" ">"
  let removeForm := between html "<form method=\"post\" action=\"/items/7\"" "</form>"
  -- What `Hx.script` sends from the meta tag, and, on a page without one, from the form's field.
  let metaHeader := between metaTag "data-header=\"" "\""
  let metaToken := between metaTag "content=\"" "\""
  let formHeader := between removeForm "data-lanes-csrf-header=\"" "\""
  let formField := between removeForm "data-lanes-csrf-field=\"" "\""
  let formToken := between removeForm s!"name=\"{formField}\" value=\"" "\""
  let status (request : Request) : Nat := (lb.send request).2.status
  let htmx (extra : List (String × String)) : List (String × String) :=
    [cookie, sameOrigin, ("hx-request", "true")] ++ extra
  [ ("csrf, own names: the page's meta tag and forms carry the sub-router's header and field, and its token",
      page.status == 200 && metaHeader == "X-XSRF-Token" && formHeader == "X-XSRF-Token"
        && formField == "_token" && metaToken == token && formToken == token),
    ("csrf, own names: an htmx POST and DELETE with the token in the header the page names are accepted, \
      and with it in X-CSRF-Token refused",
      status { method := .post, path := ["save"], headers := htmx [(metaHeader, metaToken)] } == 200
        && status { method := .delete, path := ["items", "7"], headers := htmx [(formHeader, formToken)] } == 200
        && status { method := .post, path := ["save"], headers := htmx [("x-csrf-token", metaToken)] } == 403),
    ("csrf, own names: the plain form's submit in the field the form names is accepted, and in `csrf` refused",
      status { method := .post, path := ["save"], headers := [urlencoded, cookie, sameOrigin]
               body := (encodeForm [(formField, formToken)]).toUTF8 } == 200
        && status { method := .post, path := ["save"], headers := [urlencoded, cookie, sameOrigin]
                    body := (encodeForm [("csrf", formToken)]).toUTF8 } == 403) ]

def tests : List (String × Bool) :=
  sessionTests ++ deleteTests ++ otherTests ++ viewTests ++ formTests ++ pageTests ++ ownNamesTests

end LanesTests.Csrf
