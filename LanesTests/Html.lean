/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Html.BasicSound
import Lanes.Web.Html.Sanitize
import Lanes.Web.Http.RouteSound
import Lanes.Testing.Html

/-! Tests of HTML templates, rendering and HTTP request decoding. -/

namespace LanesTests.Html

open Lanes
open scoped Lanes.Html

def checkoutRoute : Http.Route Unit := .post (.seg "checkout")

def Row (label : String) (count : Nat) : Html :=
  <li class="row" data-count={count}>{label}</li>

def Card (title : String) (children : List Html) : Html :=
  <section class="card"><h2>{title}</h2>{children}</section>

def cartId : Html.Id := .lit "cart"

def cart (items : List (String × Nat)) : Html :=
  <div id={cartId}>
    <Card title="Your cart">
      <ul>{items.map fun (label, count) => <Row label={label} count={count}/>}</ul>
    </Card>
    <button {Hx.request checkoutRoute ()} disabled={items.isEmpty}>"Checkout"</button>
    <br/>
  </div>

/-- Comparisons still parse next to templates: `<` followed by a space is never a tag. -/
def badge (count limit : Nat) : Html :=
  if count < limit then <span class="ok">{count}</span> else <span class="full">"full"</span>

def Box (title : String := "box") (children : List Html := []) : Html :=
  <section class="box"><h3>{title}</h3>{children}</section>

def Btn (label : String) (attrs : List Html.Attr := []) (children : List Html := []) : Html :=
  <button class="btn" {attrs}>{label}{children}</button>

/-- Refined positive quantity with no `Inhabited` instance, verifying `Form.parse` works directly
on proof-carrying domain types. -/
structure PosQty where
  val : Nat
  pos : val > 0
  deriving DecidableEq

def PosQty.parse (s : String) : Except String PosQty :=
  match s.toNat? with
  | some n =>
    if h : n > 0 then .ok ⟨n, h⟩ else .error "must be positive"
  | none => .error "must be a whole number"

/-- error: invalid HTML tag name <Foo.bar>: dotted names are only allowed for uppercase components -/
#guard_msgs in
example : Html := <Foo.bar/>

/-- error: an element id is an `Html.Id`, declared once and used by name: `def counterId : Html.Id := .lit "counter"`, then `id={counterId}` -/
#guard_msgs in
example : Html := <div id="counter"/>

/-- error: an element id is an `Html.Id`, declared once and used by name: `def counterId : Html.Id := .lit "counter"`, then `id={counterId}` -/
#guard_msgs in
example : Html := <Form route={checkoutRoute} csrf={.originOnly} id="counter"/>

/-- error: attribute `hx-target` is blocked in templates so the element it names stays typed; use `{Hx.target (.id someId)}` instead -/
#guard_msgs in
example : Html := <form hx-target="#out"/>

/-- error: attribute `data-hx-indicator` is blocked in templates so the element it names stays typed; use `{Hx.indicator someId}` instead -/
#guard_msgs in
example : Html := <form data-hx-indicator="#spin"/>

/-- A tag name `closest` takes is checked when it is compiled. -/
example : ¬ Hx.Target.isTag "" ∧ ¬ Hx.Target.isTag "tr.row" ∧ Hx.Target.isTag "my-row2" := by decide

/-- An id is a letter, then letters, digits, `-` and `_`: what `#id` selects as written. -/
example : Html.Id.isName "line-2_b" ∧ ¬ Html.Id.isName "" ∧ ¬ Html.Id.isName "2b"
    ∧ ¬ Html.Id.isName "a b" ∧ ¬ Html.Id.isName "a.b" ∧ ¬ Html.Id.isName "a#b" := by decide

/-- error: <br> is a void element and cannot have children -/
#guard_msgs in
example : Html := <br>"hi"</br>

/-- error: <iframe> takes no children here: text inside it is not decoded by browsers, so inline code would arrive broken. Load it from a file instead. -/
#guard_msgs in
example : Html := <iframe src="/a"><p>"hi"</p></iframe>

/-- error: attribute `onclick` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <div onclick="evil()"/>

/-- error: attribute `srcdoc` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <iframe srcdoc="x"/>

/-- error: attribute `hx-on:click` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <button hx-on:click="evil()"/>

/-- error: attribute `hx-on-click` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <button hx-on-click="evil()"/>

/-- error: attribute `hx-vals` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <div hx-vals="js:{a:alert(1)}"/>

/-- error: attribute `hx-headers` is blocked because browsers or htmx execute it as HTML or script -/
#guard_msgs in
example : Html := <div hx-headers="js:{x:alert(1)}"/>

/-- error: attribute `hx-trigger` is blocked in templates because htmx evaluates `[expr]` filters as script; use `{Hx.trigger [...]}` instead -/
#guard_msgs in
example : Html := <div hx-trigger="load[alert(1)]"/>

/-- error: attribute `hx-post` is blocked in templates so route links stay typed; use `{Hx.request route a}` instead -/
#guard_msgs in
example : Html := <button hx-post="/checkout"/>

/-- The captures of `/users/:user/posts/:post`, by name. -/
structure PostAt where
  user : Int64
  post : Int64
  deriving DecidableEq

def postRoute : Http.Route PostAt :=
  .get <| ("users" /> .int64 </> "posts" /> .int64).map
    (fun (user, post) => { user, post }) (fun r => (r.user, r.post))

def postEditRoute : Http.Route PostAt :=
  .post <| ("users" /> .int64 </> "posts" /> .int64 </ "edit").map
    (fun (user, post) => { user, post }) (fun r => (r.user, r.post))

-- A link to `postRoute` is given its captures by name: a positional pair does not compile.
/--
error: Application type mismatch: The argument
  (7, 42)
has type
  ?_ × ?_
but is expected to have type
  PostAt
in the application
  postRoute.link (7, 42)
-/
#guard_msgs in
set_option pp.mvars false in
example : String := postRoute.link (7, 42)

-- A map that drops a capture is refused: `/users/1/posts/42` and `/users/2/posts/42` would read
-- as one value, and its links would print a user that was never given.
/--
error: could not synthesize default value for parameter 'forth' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  (0,
    match a✝ with
    | (fst, post) => post)
is not definitionally equal to the right-hand side
  a✝

a✝ : Int64 × Int64
⊢ (0,
      match a✝ with
      | (fst, post) => post) =
    a✝
-/
#guard_msgs in
example : Http.Route Int64 :=
  .get <| ("users" /> .int64 </> "posts" /> .int64).map (fun (_, post) => post)
    (fun post => (0, post))

/-- A receipt's Routes section reads a route's path from its pattern, which `Path.map` keeps. -/
example : postEditRoute.path.pattern =
    .exact [.lit "users", .int64, .lit "posts", .int64, .lit "edit"] := rfl

/-- Captures given to a link swapped are another value, so another link. -/
example : postRoute.link { user := 7, post := 42 } ≠ postRoute.link { user := 42, post := 7 } :=
  fun h => absurd (congrArg PostAt.user (Http.Route.link_injective postRoute h)) (by decide)

def tests : List (String × Bool) :=
  [ ("html: elements, components, spliced lists and attributes render",
      (cart [("apple", 2)]).render ==
        "<div id=\"cart\"><section class=\"card\"><h2>Your cart</h2>"
          ++ "<ul><li class=\"row\" data-count=\"2\">apple</li></ul></section>"
          ++ "<button hx-post=\"/checkout\">Checkout</button><br></div>"),
    ("html: an id renders on a tag, on a form and on a live region, and indexes a list by key",
      let say : Html.Id := .lit "say"
      (<p id={say} aria-controls={say}/> : Html).render == "<p id=\"say\" aria-controls=\"say\"></p>"
        && (<Form route={checkoutRoute} csrf={.originOnly} id={say}/>).render.startsWith
          "<form id=\"say\" method=\"post\""
        && (say.index 3).name == "say-3" && (say.index (-3)).name == "say--3"
        && (<p id={some say}/> : Html).render == "<p id=\"say\"></p>"
        && (<p id={(none : Option Html.Id)}/> : Html).render == "<p></p>"),
    ("htmx: a target is an element's id, the element itself, the nearest of a tag, or a CSS selector",
      (Hx.target (.id (.lit "out"))).map (·.value) == [some "#out"]
        && (Hx.target .this).map (·.value) == [some "this"]
        && (Hx.target (.closest "tr")).map (·.value) == [some "closest tr"]
        && (Hx.target (.css "#a .b")).map (·.value) == [some "#a .b"]),
    ("testing: a page is read by element, whatever the order of attributes and the space between tags",
      let page := "<!DOCTYPE html><main>\n  <div class=\"c\" id=\"cart\">  <b>one</b> two</div><br>"
        ++ "<form action=\"/checkout\" method=\"post\" hx-target=\"#cart\"><input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        ++ "<form method=\"post\" hx-post=\"/checkout\" action=\"/checkout\"></form></main>"
      Testing.page page fun p =>
        ((p.byId cartId).map (·.text)) == some "  one two"
          && ((p.byId cartId).bind (·.attr? "class")) == some "c"
          && (p.elements "FORM").length == 2 && (p.elements "br").length == 1
          && ((p.formFor? checkoutRoute ()).any (·.has (Hx.request checkoutRoute ())))
          && ((p.formFor? (Http.Route.delete (.seg "checkout") : Http.Route Unit) ()).any
            (·.has (Hx.target (.id cartId))))
          && p.missingTargets.isEmpty
          && !((p.byId cartId).any (·.has [⟨"onclick", some "x"⟩]))
          && !((p.byId cartId).any (·.has [⟨"class", some "c"⟩, ⟨"onclick", some "x"⟩]))),
    ("testing: a page that does not lex or nest is no page, and checks on it fail, a check of absence too",
      !Testing.page "<p>a & b</p>" (fun _ => true)
        && !Testing.page "<p><b>x</p></b>" (fun _ => true)
        && !Testing.page "<p>open" (fun p => (p.byId cartId).isNone)
        && !Testing.page "</p>" (fun _ => true)
        && Testing.page "" (fun p => p.nodes.isEmpty)),
    ("testing: an hx-target id the page has no element of is missing; other targets are not read",
      Testing.page "<form hx-target=\"#gone\" hx-indicator=\"#spin\"></form><b id=\"spin\"></b><a hx-target=\"closest tr\"></a>"
        (fun p => p.missingTargets == ["#gone"])
        && Testing.page "<b id=\"cart\"></b><a hx-target=\"#cart>.items\"></a>" (·.missingTargets.isEmpty)
        && Testing.page "<a data-hx-target=\"#gone\"></a>" (·.missingTargets == ["#gone"])
        && Testing.page "<a hx-target=\"#a\" hx-target=\"#b\"></a>"
          (·.elements "a" |>.all fun a => a.has (Hx.target (.id (.lit "a"))) && !a.has (Hx.target (.id (.lit "b"))))
        && Testing.page "<form method=\"post\" action=\"/checkout\"><input name=\"m\" value=\"DELETE\"></form>"
          (fun p => (p.formFor? (Http.Route.delete (.seg "checkout") : Http.Route Unit) () "m").isSome
            && (p.formFor? checkoutRoute () "m").isNone)),
    ("testing: a page Lanes renders is read back as it was written",
      let page : Html := <div id={cartId}><Form route={checkoutRoute} csrf={.token "t" {}} htmx {Hx.target (.id cartId)}><button>"Go"</button></Form></div>
      Testing.page page.render fun p =>
        (p.formFor? checkoutRoute ()).any (fun f => f.has (Hx.target (.id cartId)) && f.text == "Go")
          && p.missingTargets.isEmpty
          && ((p.byId cartId).map (·.tag)) == some "div"),
    ("html: a true boolean attribute is a bare name",
      (cart []).render.contains "<button hx-post=\"/checkout\" disabled>"),
    ("html: text is escaped",
      (<p>{"<script>alert('x')</script> & more"}</p> : Html).render ==
        "<p>&lt;script&gt;alert(&#39;x&#39;)&lt;/script&gt; &amp; more</p>"),
    ("html: attribute values are escaped",
      (<a href={"\"><script>"}>"x"</a> : Html).render ==
        "<a href=\"&quot;&gt;&lt;script&gt;\">x</a>"),
    ("html: a tag name built at run time cannot inject markup",
      (Html.element "div><script" [] []).render == "<divscript></divscript>"),
    ("html: a comparison before a template is still a comparison",
      (badge 1 2).render == "<span class=\"ok\">1</span>"
        && (badge 2 2).render == "<span class=\"full\">full</span>"),
    ("html: javascript:, data:, and protocol-relative URLs are blocked, however disguised",
      (<a href={"javascript:alert(1)"}>"x"</a> : Html).render
          == "<a href=\"about:invalid#blocked\">x</a>"
        && Html.safeUrl " JaVa\tScRiPt:alert(1)" == Html.blockedUrl
        && Html.safeUrl "data:text/html,<script>" == Html.blockedUrl
        && Html.safeUrl "//example.org/x" == Html.blockedUrl
        && Html.safeUrl " //example.org/x" == Html.blockedUrl
        && Html.safeUrl "/\t/example.org/x" == Html.blockedUrl
        && Html.safeUrl "/\\example.org/x" == Html.blockedUrl
        && (Html.element "form" [⟨"ACTION", some "javascript:x"⟩] []).render
          == "<form ACTION=\"about:invalid#blocked\"></form>"),
    ("html: ordinary URLs pass through URL attributes unchanged",
      ["/accounts/1?x=a:b", "https://example.org/a", "mailto:a@example.org", "#top", "a/b:c",
        "./rel", "../rel"].all fun url => Html.safeUrl url == url),
    ("html: a script is loaded by src and has no children",
      (<script src="/app.js"></script> : Html).render == "<script src=\"/app.js\"></script>"),
    ("html: document adds the doctype",
      (<html></html> : Html).document == "<!DOCTYPE html><html></html>"),
    ("html: a fragment renders its children with nothing around them",
      (<><b>"a"</b>"b"</>).render == "<b>a</b>b"),
    ("html: a fragment whose last child is a term still closes at `</>`, next to the route operator",
      let n : Nat := 3
      let path : Http.Path (Nat × Nat) := .nat </> .nat
      (<><b>"a"</b>{n}</>).render == "<b>a</b>3" && (<>{n}</>).render == "3"
        && path.print (1, 2) == ["1", "2"]),
    ("html: a class list keeps the names whose condition holds",
      (<a class={Html.classes [("btn", true), ("active", false), ("wide", true)]}/>).render
        == "<a class=\"btn wide\"></a>"),
    ("htmx: the attribute name and the URL both come from the route",
      let transfer : Http.Route Nat := .post ("transfer" /> .nat)
      (<form {Hx.request transfer 7} {Hx.target (.id (.lit "result"))} {Hx.swap .outerHTML}/>).render
        == "<form hx-post=\"/transfer/7\" hx-target=\"#result\" hx-swap=\"outerHTML\"></form>"),
    ("htmx: triggers render in htmx's syntax",
      (<td {Hx.trigger [.load, .fromBody (.event "saved"), .every 5]}/>).render
        == "<td hx-trigger=\"load, saved from:body, every 5s\"></td>"),
    ("htmx: an event name cannot carry a script filter",
      (<td {Hx.trigger [.event "saved[alert(1)]", .every 0]}/>).render
        == "<td hx-trigger=\"savedalert1, every 1s\"></td>"),
    ("route: a link is matched by its own route and by no other",
      let account : Http.Route Nat := .get ("accounts" /> .nat)
      let transfer : Http.Route Unit := .post (.seg "transfer")
      let request : Http.Request := { method := .get, path := ["accounts", "42"] }
      account.link 42 == "/accounts/42"
        && (account.match? request).map Prod.fst == some 42
        && (transfer.match? request).isNone
        && (account.match? { request with path := ["accounts", "42", "x"] }).isNone
        && (account.match? { request with path := ["accounts", "x"] }).isNone
        && (account.match? { request with method := .post }).isNone),
    ("route: a link escapes what a segment may not carry",
      let file : Http.Route Http.Slug := .get ("files" /> .slug)
      (Http.Slug.ofString? "a b c%é~").map file.link == some "/files/a%20b%20c%25%C3%A9~"
        && Http.percentDecode (Http.percentEncode "a/b c%é~") == some "a/b c%é~"),
    ("route: empty, dot, or slash segments are not slugs",
      ["", ".", "..", "a/b", "a\\b", "../etc"].all (fun s => (Http.Slug.ofString? s).isNone)
        && ((Http.Route.get ("files" /> .slug)).match?
            { method := .get, path := ["files", ".."] }).isNone
        && ((Http.Route.get ("files" /> .slug)).match?
            { method := .get, path := ["files", "a/b"] }).isNone),
    ("html: bare hx-on and data-hx-on attributes are blocked",
      ["hx-on", "hx-on:click", "hx-on-click", "data-hx-on", "data-hx-on:click", "data-hx-on-click",
        "DATA-HX-ON:click"].all fun name =>
        (Html.element "div" [{ name, value := some "alert(1)" }] []).render == "<div></div>"),
    ("sse: Event.encode neutralizes CR/LF in event, id, and data so frames cannot be forged",
      let ev : Http.Sse.Event :=
        { event := some "ok\n\nevent: forged\ndata: evil"
          id := some "1\r\ndata: forged"
          data := "line1\r\nline2\rline3" }
      let parsed := Http.Sse.parse ((String.fromUTF8? ev.encode).getD "").toList
      let expected : Http.Sse.Event :=
        { event := some "okevent: forgeddata: evil"
          id := some "1data: forged"
          data := "line1\nline2\nline3" }
      parsed == [expected]),
    ("route: a number has one spelling",
      let account : Http.Route Nat := .get ("accounts" /> .nat)
      (account.match? { method := .get, path := ["accounts", "7"] }).map Prod.fst == some 7
        && (account.match? { method := .get, path := ["accounts", "007"] }).isNone
        && (account.match? { method := .get, path := ["accounts", "1_000"] }).isNone),
    ("http: form data decodes percent escapes and plus",
      Http.parseForm "name=Ada+Lovelace&q=a%26b%3Dc&flag" ==
        [("name", "Ada Lovelace"), ("q", "a&b=c"), ("flag", "")]),
    ("http: a malformed escape is dropped, not guessed",
      Http.parseForm "a=%zz&b=1" == [("b", "1")]),
    ("http: a form written by encodeForm decodes to its fields",
      let fields := [("name", "Ada Lovelace"), ("q", "a&b=c+d"), ("é", "%41"), ("", "")]
      Http.parseForm (Http.encodeForm fields) == fields),
    ("http: percent decoding handles UTF-8",
      Http.percentDecode "caf%C3%A9" == some "café"),
    ("html: arrays and options splice as children, integers and options as attributes",
      (<p data-n={(-3 : Int)} title={(none : Option String)} lang={some "en"}>
          {#["a", "b"]}{(none : Option String)}{some "c"}</p> : Html).render
        == "<p data-n=\"-3\" lang=\"en\">abc</p>"
        && (default : Html).render == "" && Html.empty.render == ""),
    ("htmx: confirm, boost, push-url and indicator name their attributes",
      (<form {Hx.confirm "Sure?"} {Hx.boost} {Hx.pushUrl} {Hx.indicator (.lit "spin")}/>).render
        == "<form hx-confirm=\"Sure?\" hx-boost=\"true\" hx-push-url=\"true\" "
          ++ "hx-indicator=\"#spin\"></form>"),
    ("htmx: a stream of events names its route's link and the message it swaps in",
      let feed : Http.Route Unit := .get ("timeline" /> .seg "events")
      (<div {Hx.events feed ()}/>).render
        == "<div hx-ext=\"sse\" sse-connect=\"/timeline/events\" sse-swap=\"message\"></div>"),
    ("htmx: a request htmx made is told apart, and a redirect names the route's link",
      let account : Http.Route Nat := .get ("accounts" /> .nat)
      Http.Request.isHtmx { method := .get, path := [], headers := [("hx-request", "true")] }
        && !Http.Request.isHtmx { method := .get, path := [] }
        && (Http.Response.empty.hxRedirect account 4).headers == [("hx-redirect", "/accounts/4")]),
    ("http: responses carry their content type, location and headers",
      (Http.Response.json "{}").headers == [("content-type", "application/json")]
        && (Http.Response.redirect "/a").status == 303
        && (Http.Response.redirect "/a").headers == [("location", "/a")]
        && ((Http.Response.text "x").withHeader "a" "b").headers.getLast? == some ("a", "b")
        && Http.Response.empty.noStore.headers == [("cache-control", "no-store")]
        && Http.Response.empty.noFraming.headers
          == [("content-security-policy", "frame-ancestors 'none'")]),
    ("route: two captures read by name, link and match back, and a trailing segment after them",
      let request (method : Http.Method) (path : List String) : Http.Request := { method, path }
      postRoute.link { user := 7, post := 42 } == "/users/7/posts/42"
        && postRoute.link { user := 42, post := 7 } == "/users/42/posts/7"
        && ((postRoute.match? (request .get ["users", "7", "posts", "42"])).map (·.1))
          == some { user := 7, post := 42 }
        && (postRoute.match? (request .get ["users", "7", "posts", "x"])).isNone
        && (postRoute.match? (request .get ["users", "7", "posts", "42", "edit"])).isNone
        && postEditRoute.link { user := 7, post := 42 } == "/users/7/posts/42/edit"
        && ((postEditRoute.match? (request .post ["users", "7", "posts", "42", "edit"])).map
          (·.1.post)) == some 42),
    ("route: put, patch and delete routes take their methods, and a path appended to another reads both",
      let item : Http.Route (Nat × Http.Slug) := .put ("items" /> .nat </> .slug)
      let request (method : Http.Method) : Http.Request := { method, path := ["items", "3", "x"] }
      ((item.match? (request .put)).map fun ((n, s), _) => (n, toString s)) == some (3, "x")
        && (item.match? (request .get)).isNone
        && (Http.Route.patch (.seg "a")).method == .patch
        && (Http.Route.delete (.seg "a")).method == .delete),
    ("html: colon/dot attributes, hyphenated custom elements, qualified components, and Int64 render",
      let id : Int64 := 42
      let el : Html :=
        <my-widget xml:lang="en" x-on:click.prevent="stop()" x-on:click.prevent.stop="s()" x-on:click.1="n()" xlink:href="/icon.svg" data-id={id}>
          <LanesTests.Html.Row label="ok" count={3}/>{id}
        </my-widget>
      el.render ==
        "<my-widget xml:lang=\"en\" x-on:click.prevent=\"stop()\" x-on:click.prevent.stop=\"s()\" x-on:click.1=\"n()\" xlink:href=\"/icon.svg\" data-id=\"42\">"
          ++ "<li class=\"row\" data-count=\"3\">ok</li>42</my-widget>"),
    ("html: double-colon attrs, numeric tag/attr segments, and unified <Comp/> and <Comp></Comp> render",
      let selfBox := <Box/>
      let pairedBox := <Box></Box>
      let pairedRow := <Row label="r" count={1}></Row>
      let el :=
        <my-2 custom::event="done()" data-1="a" aria-col-2="b">
          {selfBox}<Box title="hi"/>
        </my-2>
      selfBox.render == pairedBox.render
        && pairedRow.render == (<Row label="r" count={1}/>).render
        && el.render ==
          "<my-2 custom::event=\"done()\" data-1=\"a\" aria-col-2=\"b\">"
            ++ "<section class=\"box\"><h3>box</h3></section>"
            ++ "<section class=\"box\"><h3>hi</h3></section></my-2>"),
    ("html: srcdoc, on*, hx-on:*, and hx-on-* handlers are dropped, and URL attrs block javascript: and //",
      (Html.element "iframe" [⟨"srcdoc", some "<script>x</script>"⟩, ⟨"ONLOAD", some "evil()"⟩,
          ⟨"onclick", some "evil()"⟩, ⟨"hx-on:click", some "evil()"⟩,
          ⟨"HX-ON::after-request", some "evil()"⟩, ⟨"hx-on-click", some "evil()"⟩,
          ⟨"id", some "ok"⟩] []).render == "<iframe id=\"ok\"></iframe>"
        && (Html.element "object" [⟨"data", some "javascript:alert(1)"⟩] []).render
          == "<object data=\"about:invalid#blocked\"></object>"
        && (Html.element "video" [⟨"poster", some "javascript:alert(1)"⟩] []).render
          == "<video poster=\"about:invalid#blocked\"></video>"
        && (Html.element "a" [⟨"ping", some "javascript:alert(1)"⟩, ⟨"cite", some "data:text/html,x"⟩,
            ⟨"href", some "//evil.example/x"⟩] []).render
          == "<a ping=\"about:invalid#blocked\" cite=\"about:invalid#blocked\" href=\"about:invalid#blocked\"></a>"),
    ("html: rawTextTags drop children while rcdataTags (textarea, title) render escaped text only",
      (Html.element "iframe" [] [.text "raw"]).render == "<iframe></iframe>"
        && (Html.element "noscript" [] [.element "img" [] []]).render == "<noscript></noscript>"
        && (Html.element "xmp" [] [.text "<b>x</b>"]).render == "<xmp></xmp>"
        && (<textarea name="body">{"a < b & </textarea>"}</textarea> : Html).render
          == "<textarea name=\"body\">a &lt; b &amp; &lt;/textarea&gt;</textarea>"
        && (<title>{"A & B"}</title> : Html).render == "<title>A &amp; B</title>"
        && (Html.element "textarea" [] [.text "ok", .element "script" [] [.text "evil"]]).render
          == "<textarea>ok</textarea>"),
    ("sanitize: hx-on:* / hx-on-* and protocol-relative URLs are stripped even if listed in policy",
      let permissive : Html.Policy := {
        tags := [("a", ["href", "hx-on:click", "hx-on-click", "hx-on::load"])] }
      (Html.sanitize permissive "<a href=\"//evil.example/a\" hx-on:click=\"x()\" hx-on-click=\"y()\" hx-on::load=\"z()\">ok</a>").render
          == "<a>ok</a>"
        && (Html.sanitize Html.Policy.basic "<a href=\" //evil.example/a\">ok</a>").render == "<a>ok</a>"
        && (Html.sanitize Html.Policy.basic "<a href=\"/\t/evil.example/a\">ok</a>").render == "<a>ok</a>"
        && (Html.sanitize Html.Policy.basic "<a href=\"/\\evil.example/a\">ok</a>").render == "<a>ok</a>"),
    ("sanitize: self-closing skipped tags do not corrupt skip depth and preserve following content",
      (Html.sanitize Html.Policy.basic "<svg><svg/><p>hi</p></svg><p>after</p>").render == "<p>after</p>"
        && (Html.sanitize Html.Policy.basic "<svg><svg a=\"1\" /></svg><p>after</p>").render == "<p>after</p>"
        && (Html.sanitize Html.Policy.basic "<svg/><p>after</p>").render == "<p>after</p>"
        && (Html.sanitize Html.Policy.basic "<math><math/>secret</math><p>after</p>").render == "<p>after</p>"
        && (Html.sanitize Html.Policy.basic "<script/>alert(1)</script><p>after</p>").render == "<p>after</p>"),
    ("html: 20,000-tag Html.sanitize and Html.render run in linear time",
      let n := 20000
      let big := String.join (List.replicate n "<p>a</p>")
      let sanitized := (Html.sanitize Html.Policy.basic big).render
      let rendered := (Html.fragment (List.replicate n (<span class="x">"ok"</span> : Html))).render
      sanitized == big && rendered.length == n * "<span class=\"x\">ok</span>".length),
    ("html: srcset, imagesrcset, ping, and extra URL attrs block javascript:, data:, and //",
      let goodSrcset := "https://cdn.example/w_100,h_200/a.png 1x, /img-2x.png 2x"
      (<img srcset={goodSrcset}/> : Html).render == s!"<img srcset=\"{goodSrcset}\">"
        && (<img srcset={"https://ok.example/a.png 1x, javascript:alert(1) 2x"}/> : Html).render
          == "<img srcset=\"about:invalid#blocked\">"
        && (<img srcset={"data:image/svg+xml,<svg>"}/> : Html).render
          == "<img srcset=\"about:invalid#blocked\">"
        && (<img srcset={"//evil.example/a.png 1x"}/> : Html).render
          == "<img srcset=\"about:invalid#blocked\">"
        && (Html.element "link" [⟨"imagesrcset", some "a.png, javascript:alert(1)"⟩] []).render
          == "<link imagesrcset=\"about:invalid#blocked\">"
        && (Html.element "a" [⟨"ping", some "https://a.example https://b.example"⟩] []).render
          == "<a ping=\"https://a.example https://b.example\"></a>"
        && (Html.element "a" [⟨"ping", some "https://a.example javascript:alert(1)"⟩] []).render
          == "<a ping=\"about:invalid#blocked\"></a>"
        && (Html.element "td" [⟨"background", some "javascript:alert(1)"⟩] []).render
          == "<td background=\"about:invalid#blocked\"></td>"
        && (Html.element "img" [⟨"longdesc", some "//evil.example/d"⟩, ⟨"lowsrc", some "data:text/html,x"⟩] []).render
          == "<img longdesc=\"about:invalid#blocked\" lowsrc=\"about:invalid#blocked\">"),
    ("sanitize: srcset, imagesrcset, ping, is, style, and hx-* / data-hx-* are stripped even if listed in policy",
      let permissive : Html.Policy := {
        tags := [("img", ["src", "srcset", "imagesrcset", "style", "is", "hx-get", "data-hx-post"]),
          ("a", ["href", "ping", "hx-vals", "hx-trigger"])] }
      (Html.sanitize permissive
        "<img src=\"/a.png\" srcset=\"/a.png 1x\" imagesrcset=\"/a.png 1x\" style=\"x\" is=\"evil-img\" hx-get=\"/x\" data-hx-post=\"/y\"><a href=\"/ok\" ping=\"https://t.example\" hx-vals=\"js:{a:1}\" hx-trigger=\"load\">go</a>").render
        == "<img src=\"/a.png\"><a href=\"/ok\">go</a>"),
    ("html: safe raw-text nodes escape closing tags for script, JSON, JSON-LD, style, and noscript",
      (Html.rawScript "if (a < b) { const s = \"</script></SCRIPT>\"; }").render
          == "<script>if (a < b) { const s = \"<\\/script><\\/SCRIPT>\"; }</script>"
        && (Html.scriptNonce "abc123" "console.log('</ScRiPt>')" [⟨"onclick", some "evil()"⟩]).render
          == "<script nonce=\"abc123\">console.log('<\\/ScRiPt>')</script>"
        && (Html.scriptJson "{\"a\":\"</script><!--<script>&>\"}" [⟨"id", some "data"⟩]).render
          == "<script type=\"application/json\" id=\"data\">{\"a\":\"\\u003c/script\\u003e\\u003c!--\\u003cscript\\u003e\\u0026\\u003e\"}</script>"
        && (Html.jsonLd "{\"@type\":\"Thing\",\"name\":\"A</script>B\"}").render
          == "<script type=\"application/ld+json\">{\"@type\":\"Thing\",\"name\":\"A\\u003c/script\\u003eB\"}</script>"
        && (Html.rawStyle "body { color: #111; } /* </style></STYLE> */").render
          == "<style>body { color: #111; } /* <\\/style><\\/STYLE> */</style>"
        && (Html.styleNonce "s1" "p{margin:0}").render
          == "<style nonce=\"s1\">p{margin:0}</style>"
        && (Html.noscript [<p>"Enable JS: "{"<b>no</b>"}</p>]).render
          == "<noscript><p>Enable JS: &lt;b&gt;no&lt;/b&gt;</p></noscript>"
        && (Html.rawNoscript "x</noscript><script>evil()</script>").render
          == "<noscript>x<\\/noscript><script>evil()</script></noscript>"
        && (Html.Sanitize.prune Html.Policy.basic (Html.rawScript "alert(1)")).render == ""),
    ("html: uppercase components support {attrs} spreading",
      let single : Html := <Btn label="Go" {Hx.target (.id (.lit "out"))}/>
      let multi : Html := <Btn label="Save" {Hx.target .this} {Hx.swap .outerHTML}><span>"!"</span></Btn>
      single.render == "<button class=\"btn\" hx-target=\"#out\">Go</button>"
        && multi.render == "<button class=\"btn\" hx-target=\"this\" hx-swap=\"outerHTML\">Save<span>!</span></button>"),
    ("form: Form.parse handles refined non-Inhabited domain types and accumulates all errors via <*>",
      let slugParse (s : String) : Except String Http.Slug :=
        match Http.Slug.ofString? s with | some sl => .ok sl | none => .error "invalid slug"
      let orderParser : Form.Parser (Http.Slug × PosQty) :=
        Prod.mk <$> Form.parse "slug" slugParse <*> Form.parse "qty" PosQty.parse
      let okRes := Form.runData orderParser (Form.Data.ofFields [("slug", "widget-1"), ("qty", "3")])
      let badRes := Form.runData orderParser (Form.Data.ofFields [("slug", "../etc"), ("qty", "0")])
      let optParser := Form.parseOptional "qty" PosQty.parse
      let optNone := Form.runData optParser (Form.Data.ofFields [("qty", "   ")])
      let optSome := Form.runData optParser (Form.Data.ofFields [("qty", "5")])
      let attemptParser : Form.Parser (Http.Slug × PosQty) := do
        let s? ← Form.attempt (Form.parse "slug" slugParse)
        let q? ← Form.attempt (Form.parse "qty" PosQty.parse)
        match s?, q? with
        | some s, some q => return (s, q)
        | _, _ => Form.fail
      let attemptBad := Form.runData attemptParser (Form.Data.ofFields [("slug", ""), ("qty", "nope")])
      (match okRes with
        | .ok (sl, q) => sl.text == "widget-1" && q.val == 3
        | .error _ => false)
        && (match badRes with
          | .error d => d.error? "slug" == some "invalid slug" && d.error? "qty" == some "must be positive"
          | .ok _ => false)
        && optNone.toOption == some none
        && (match optSome with | .ok (some q) => q.val == 5 | _ => false)
        && (match attemptBad with
          | .error d => d.error? "slug" == some "is required" && d.error? "qty" == some "must be a whole number"
          | .ok _ => false)),
    ("form: multi-valued fields (Data.all, Form.all, Form.parseAll, checkbox fallback)",
      let d := Form.Data.ofFields [("tag", "lean"), ("tag", " "), ("tag", "web"), ("qty", "2"), ("qty", "0"), ("qty", "bad")]
      let allTags := Form.runData (Form.all "tag") d
      let allRawTags := Form.runData (Form.allRaw "tag") d
      let reqEmpty := Form.runData (Form.requiredAll "missing" "pick one") d
      let goodQtys := Form.runData (Form.parseAll "qty" PosQty.parse)
        (Form.Data.ofFields [("qty", "1"), ("qty", "4")])
      let badQtys := Form.runData (Form.parseAll "qty" PosQty.parse) d
      let cbFallbackOn := Form.runData (Form.checkbox "agree")
        (Form.Data.ofFields [("agree", "0"), ("agree", "1")])
      let cbFallbackOff := Form.runData (Form.checkbox "agree")
        (Form.Data.ofFields [("agree", "0")])
      d.all "tag" == ["lean", " ", "web"]
        && d.hasValue "tag" "web" && !d.hasValue "tag" "rust"
        && allTags.toOption == some ["lean", "web"]
        && allRawTags.toOption == some ["lean", " ", "web"]
        && (match reqEmpty with | .error e => e.error? "missing" == some "pick one" | .ok _ => false)
        && (match goodQtys with | .ok qs => qs.map (·.val) == [1, 4] | .error _ => false)
        && (match badQtys with
          | .error e => e.errorsFor "qty" == ["must be positive", "must be a whole number"]
          | .ok _ => false)
        && cbFallbackOn.toOption == some true
        && cbFallbackOff.toOption == some false),
    ("form: plain HTML PUT/PATCH/DELETE forms emit _method and overrideMethod only overrides POST",
      let putR : Http.Route Nat := .put ("items" /> .nat)
      let patchR : Http.Route Nat := .patch ("items" /> .nat)
      let delR : Http.Route Nat := .delete ("items" /> .nat)
      let postR : Http.Route Unit := .post (.seg "items")
      let formHdr := [("content-type", "application/x-www-form-urlencoded")]
      let postDelReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := formHdr, body := "_method=delete".toUTF8 }
      let postPutReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := formHdr, body := "_method=PUT".toUTF8 }
      let postPatchReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := formHdr, body := "_method=patch".toUTF8 }
      let getAttackReq : Http.Request :=
        { method := .get, path := ["items", "1"], headers := formHdr, body := "_method=DELETE".toUTF8 }
      let postBadReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := formHdr, body := "_method=GET".toUTF8 }
      let postJsonReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := [("content-type", "application/json")],
          body := "_method=DELETE".toUTF8 }
      let postNoCtReq : Http.Request :=
        { method := .post, path := ["items", "1"], headers := [], body := "_method=DELETE".toUTF8 }
      (Form putR 3 (csrf := .originOnly)).render
          == "<form method=\"post\" action=\"/items/3\"><input type=\"hidden\" name=\"_method\" value=\"PUT\"></form>"
        && (Form patchR 3 (csrf := .originOnly) (methodField := "m")).render
          == "<form method=\"post\" action=\"/items/3\"><input type=\"hidden\" name=\"m\" value=\"PATCH\"></form>"
        && (Form delR 3 (csrf := .originOnly) (htmx := true)).render
          == "<form method=\"post\" action=\"/items/3\" hx-delete=\"/items/3\" hx-params=\"not _method\"><input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && (Form postR (csrf := .originOnly)).render == "<form method=\"post\" action=\"/items\"></form>"
        && Form.overrideMethod postDelReq == .delete
        && Form.overrideMethod postPutReq == .put
        && Form.overrideMethod postPatchReq == .patch
        && Form.overrideMethod getAttackReq == .get
        && Form.overrideMethod postBadReq == .post
        && Form.overrideMethod postJsonReq == .post
        && postJsonReq.form == []
        && Form.overrideMethod postNoCtReq == .post),
    ("html: hx-vals, hx-headers, and hx-trigger with [expr] filters are blocked at render time",
      ["hx-vals", "data-hx-vals", "HX-VALS", "hx-headers", "data-hx-headers", "HX-HEADERS"].all (fun name =>
          (Html.element "div" [⟨name, some "js:{a:alert(1)}"⟩] []).render == "<div></div>")
        && (Html.element "div" [⟨"hx-trigger", some "click[alert(1)]"⟩] []).render == "<div></div>"
        && (Html.element "div" [⟨"data-hx-trigger", some "load[evil()]"⟩] []).render == "<div></div>"
        && (Html.element "div" [⟨"HX-TRIGGER", some "revealed[1]"⟩] []).render == "<div></div>"
        && (<div {Hx.trigger [.click, .every 5]}/> : Html).render
          == "<div hx-trigger=\"click, every 5s\"></div>"),
    ("form: Form never renders the CSRF hidden input on GET routes (plain or htmx)",
      let getR : Http.Route Unit := .get (.seg "search")
      let postR : Http.Route Unit := .post (.seg "search")
      let getPlain := Form getR (csrf := .token "secret-tok" {})
      let getHtmx := Form getR (csrf := .token "secret-tok" {}) (htmx := true)
      let postPlain := Form postR (csrf := .token "secret-tok" {})
      getPlain.render == "<form method=\"get\" action=\"/search\"></form>"
        && getHtmx.render == "<form method=\"get\" action=\"/search\" hx-get=\"/search\"></form>"
        && !getPlain.render.contains "secret-tok"
        && !getHtmx.render.contains "secret-tok"
        && postPlain.render == "<form method=\"post\" action=\"/search\" data-lanes-csrf-field=\"csrf\"><input type=\"hidden\" name=\"csrf\" value=\"secret-tok\"></form>"),
    ("form: parseOption, present, nonNegInt64, failOn, and runFirst cover valid, negative, overflow, and non-numeric fields",
      let reqOf (fields : List (String × String)) : Http.Request :=
        { method := .post, path := ["submit"], body := (Http.encodeForm fields).toUTF8 }
      let p : Form.Parser (Http.Slug × String × Int64) := do
        let sl ← Form.parseOption "slug" Http.Slug.ofString? "bad slug"
        let pw ← Form.present "password" "missing password"
        if pw.length < 4 then
          Form.failOn "password" "too short"
        let id ← Form.nonNegInt64 "id" "not an int" "out of range"
        return (sl, pw, id)
      let ok0 := Form.runFirst p (reqOf [("slug", "hello"), ("password", "  ab"), ("id", "0")])
      let okMax := Form.runFirst (Form.nonNegInt64 "id" "not an int" "out of range")
        (reqOf [("id", "9223372036854775807")])
      let negErr := Form.runFirst p (reqOf [("slug", "hello"), ("password", "abcd"), ("id", "-1")])
      let overErr := Form.runFirst p
        (reqOf [("slug", "hello"), ("password", "abcd"), ("id", "9223372036854775808")])
      let nanErr := Form.runFirst p (reqOf [("slug", "hello"), ("password", "abcd"), ("id", "abc")])
      let slugErr := Form.runFirst p (reqOf [("slug", "../x"), ("password", "abcd"), ("id", "1")])
      let shortErr := Form.runFirst p (reqOf [("slug", "hello"), ("password", ""), ("id", "1")])
      let fallbackErr := Form.runFirst (Form.fail : Form.Parser Nat) (reqOf []) "fallback"
      let errOf {α : Type} : Except String α → Option String
        | .error e => some e
        | .ok _ => none
      (match ok0 with
        | .ok (sl, pw, n) => sl.text == "hello" && pw == "  ab" && n == 0
        | .error _ => false)
        && okMax.toOption == some Int64.maxValue
        && errOf negErr == some "out of range"
        && errOf overErr == some "out of range"
        && errOf nanErr == some "not an int"
        && errOf slugErr == some "bad slug"
        && errOf shortErr == some "too short"
        && errOf fallbackErr == some "fallback"),
    ("html: rawScript escapes <!--, foreign <svg>/<math> omit .raw nodes, and hx-* attrs pass through safeUrl",
      let escapedScript := Html.rawScript "<!--<script>alert(1)</script>"
      let svgRaw : Html := <svg>{Html.rawStyle "<img src=x onerror=alert(1)>"}<circle/></svg>
      let mathRaw : Html := <math><g>{Html.rawScript "alert(1)"}</g></math>
      let hxAttrs := ["hx-get", "hx-post", "hx-put", "hx-patch", "hx-delete",
        "data-hx-get", "data-hx-post", "data-hx-put", "data-hx-patch", "data-hx-delete"]
      escapedScript.render == "<script><\\!--<script>alert(1)<\\/script></script>"
        && Html.lex escapedScript.render == some escapedScript.tokens
        && (Html.lex "<script><!--<script></script>").isNone
        && svgRaw.render == "<svg><circle></circle></svg>"
        && Html.lex svgRaw.render == some svgRaw.tokens
        && mathRaw.render == "<math><g></g></math>"
        && Html.lex mathRaw.render == some mathRaw.tokens
        && hxAttrs.all (fun name =>
          (Html.element "button" [⟨name, some "javascript:alert(1)"⟩] []).render
            == s!"<button {name}=\"about:invalid#blocked\"></button>"
          && (Html.element "button" [⟨name, some "//evil.example/p"⟩] []).render
            == s!"<button {name}=\"about:invalid#blocked\"></button>"
          && (Html.element "button" [⟨name, some "/safe/path"⟩] []).render
            == s!"<button {name}=\"/safe/path\"></button>")) ]

end LanesTests.Html
