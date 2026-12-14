# Forms and htmx

A form that targets a route is the component `Form` (`Lanes/Web/Html/Form.lean`). It takes the
route, so its method and action cannot disagree with the router, and for a route that is not `GET`
it must say how its submit passes the sub-router's CSRF check: leaving `csrf` out does not compile.

The API: [`Lanes.Web.Html.Form`](https://tacitresearch.github.io/lanes/Lanes/Web/Html/Form.html) and
[`Lanes.Web.Html.Htmx`](https://tacitresearch.github.io/lanes/Lanes/Web/Html/Htmx.html).

```lean
<Form route={Routes.say} csrf={.token r.me.csrfToken r.csrf} id={sayId}>
  <input name="line"/>
  <button type="submit">"Say"</button>
</Form>
```

- `csrf={.token t r.csrf}` renders the hidden field the check reads. `t` is the session's token:
  the `csrfToken` of the `AuthenticatedAs` a handler is given, or `Auth.formToken keys sessionKey`.
  `r.csrf` is the field and header the sub-router reads it from (`Http.CsrfNames`, set by its
  `AuthScheme.csrf`), which the sub-router hands each of its handlers: a form takes its names from
  there, never from the caller, so it sends its token where its sub-router reads it.
- `csrf={.originOnly}` renders no field. A sub-router checks only the `Origin` of a request that
  has no session, so this is what a form of an application without sessions says. Under a cookie
  session such a submit is answered `403`.
- A `GET` form takes no `csrf` and renders none: its fields go into the URL.
- `path={…}` gives the route's path parameters, when it has any. A `PUT`, `PATCH` or `DELETE`
  route is posted with a hidden `_method` field.
- `id={…}` is the form's `Html.Id` (below).

For htmx, serve `Hx.script` and put `Hx.Head` in the page's `<head>` with the same value the forms
take:

```lean
<head><title>"Shelf"</title><Hx.Head csrf={.token r.me.csrfToken r.csrf}/></head>
…
<Form route={Routes.save} csrf={.token r.me.csrfToken r.csrf} htmx {Hx.target (.id outId)}>…</Form>
<div id={outId}></div>
<button {Hx.request Routes.remove 7}>"Remove"</button>
…
.static "assets" [stylesheet, Hx.script]
```

`Hx.script` is htmx 2.0.11, vendored, followed by a few lines that send the token `Hx.Head`
rendered in the sub-router's header (`X-CSRF-Token` unless its `AuthScheme.csrf` names another,
which `Hx.Head` then renders) with every htmx request that is not a `GET`. That is how
an htmx element that is in no form, and an htmx `DELETE` (whose fields htmx sends in the URL),
pass the check: `hx-headers` and `hx-vals` are refused in templates, because htmx evaluates them.
The same lines turn that evaluation off, keep htmx from running a `<script>` it swaps in, and
have it swap in a `422`, the status of a form answered with its errors.

A `Form` with `htmx` is still the plain form, with `method`, `action` and its hidden fields, so it
submits where the script did not load. For an htmx `DELETE` it also renders `hx-params`, which
keeps the token and `_method` fields out of the URL, and the script sends the form's token in the
header when the page has no `Hx.Head`, read from the field the form's `data-lanes-csrf-field`
names. `Form` renders that attribute with the token's field whenever it has a token, so an
`Hx.request` element inside a `Form` without `htmx` sends the token too, and the token's header as
`data-lanes-csrf-header` when it is not the default. `examples/counter` submits its form by htmx;
`LanesTests/Csrf.lean` has the cases of the check.

## Element ids

An element that something else names (a form htmx swaps, a live region, the element an answer
goes into) has an `Html.Id`, declared once beside its view and used by name everywhere:

```lean
def sayId : Html.Id := .lit "say"

<Form route={Routes.say} csrf={.originOnly} id={sayId} htmx {Hx.target (.id sayId)} {Hx.swap .outerHTML}>…</Form>
<Live of={live} id={linesId} tag="ul">…</Live>
<li id={lineId.index n.id.toInt}>…</li>
```

- `.lit "say"` is checked when it is compiled: a letter, then letters, digits, `-` and `_`, so
  `#say` is a selector that names it as written. `id.index k` is the id of the element of a list
  with the key `k` (`say-3`).
- `id={…}` on a tag or a component takes an `Html.Id`, or an `Option Html.Id` for an element
  that has an id only sometimes; `id="say"` does not compile. Other attributes that name an
  element take one too: `for={fieldId}`, `aria-controls={…}`.
- `Hx.target` takes `Hx.Target`: `.id i`, `.this` (the element that makes the request),
  `.closest "tr"` (a tag name, checked when it is compiled), and `.css "…"`, a selector htmx
  reads as written, as the last resort. `Hx.indicator` takes an `Html.Id`. `hx-target="…"` and
  `hx-indicator="…"` do not compile in a template.

The type keeps a target's id and its element's id the same name; that the element is on the page
is what a test checks, with `Page.missingTargets` (below).

## Testing a page

`Lanes.Testing.page r fun p => …` reads the body of `r` as `Html.lex` does and nests its elements;
a body that does not lex or nest is no page, and the check is `false`, a check that something is
absent included. A check reads what the page means, so reordering an element's attributes or
re-indenting breaks none. It is the one way a test reads a page's markup; there is no scanner of
its tags beside it:

```lean
page home fun p =>
  (p.formFor? Web.Routes.say ()).any (·.has (Hx.request Web.Routes.say () ++ Hx.target (.id Web.sayId)))
    && (p.byId Web.linesId).any (·.attr? "data-lanes-live" == some (Web.Routes.home.link ()))
    && (p.elements "li").map (·.text) == ["hi", "hello"]
    && p.missingTargets.isEmpty
```

- `p.byId i` is the element whose id is `i`; `p.elements "li"` every element of a tag, in order.
- `p.formFor? route a` is the form that submits to `route` with `a`: its method, a `_method`
  field read, and its action. `f.field? name` is the value one of its fields holds, and
  `f.formData` what it sends as it is (its successful controls: the CSRF token among them).
  `Testing.Browser.submit b page route a q fields` submits that form of `page` as a browser does,
  `fields` filled in over the form's fields of those names (so a test forges the token by naming
  `csrf`), and answers `none` when the page has no such form.
- `e.attr? "href"`, `e.text` (its descendants' text) and `e.has attrs`, which reads the typed
  attributes of a view, `Hx.request`, `Hx.target`, `Hx.swap`, as the browser does.
- `p.missingTargets` lists the `hx-target` and `hx-indicator` ids no element of the page has. Ask
  it of each whole page with an htmx form, the ones a refusal is answered on too; a piece htmx
  swaps in names an element of the page around it.

`shows r "…"` stays for text a person reads. `LanesTests/Html.lean` has the cases.

