# Forms and htmx

A form that targets a route is the component `Form` (`Lanes/Web/Html/Form.lean`). It takes the
route, so its method and action cannot disagree with the router, and for a route that is not `GET`
it must say how its submit passes the sub-router's CSRF check: leaving `csrf` out does not compile.

```lean
<Form route={Routes.say} csrf={.token me.csrfToken} id="say">
  <input name="line"/>
  <button type="submit">"Say"</button>
</Form>
```

- `csrf={.token t}` renders the hidden field the check reads. `t` is the session's token: the
  `csrfToken` of the `AuthenticatedAs` a handler is given, or `Auth.formToken keys sessionKey`.
- `csrf={.originOnly}` renders no field. A sub-router checks only the `Origin` of a request that
  has no session, so this is what a form of an application without sessions says. Under a cookie
  session such a submit is answered `403`.
- A `GET` form takes no `csrf` and renders none: its fields go into the URL.
- `path={…}` gives the route's path parameters, when it has any. A `PUT`, `PATCH` or `DELETE`
  route is posted with a hidden `_method` field.

For htmx, serve `Hx.script` and put `Hx.Head` in the page's `<head>` with the same value the forms
take:

```lean
<head><title>"Shelf"</title><Hx.Head csrf={.token me.csrfToken}/></head>
…
<Form route={Routes.save} csrf={.token me.csrfToken} htmx {Hx.target "#out"}>…</Form>
<button {Hx.request Routes.remove 7}>"Remove"</button>
…
.static "assets" [stylesheet, Hx.script]
```

`Hx.script` is htmx 2.0.11, vendored, followed by a few lines that send the token `Hx.Head`
rendered in the `X-CSRF-Token` header of every htmx request that is not a `GET` (pass
`csrfHeader` to `Hx.Head` when the sub-router's `AuthScheme.csrfHeader` is another). That is how
an htmx element that is in no form, and an htmx `DELETE` (whose fields htmx sends in the URL),
pass the check: `hx-headers` and `hx-vals` are refused in templates, because htmx evaluates them.
The same lines turn that evaluation off, keep htmx from running a `<script>` it swaps in, and
have it swap in a `422`, the status of a form answered with its errors.

A `Form` with `htmx` is still the plain form, with `method`, `action` and its hidden fields, so it
submits where the script did not load. For an htmx `DELETE` it also renders `hx-params`, which
keeps the token and `_method` fields out of the URL, and the script sends the form's token in the
header when the page has no `Hx.Head`, read from the field the form's `data-lanes-csrf-field`
names. `Form` renders that attribute with its `csrfField` whenever it has a token, so an
`Hx.request` element inside a `Form` without `htmx` sends the token too. A sub-router whose
`AuthScheme.csrfField` or `csrfHeader` is not the default passes the same names to `Form`
(`csrfField`, `csrfHeader`), which renders the header as `data-lanes-csrf-header`. `examples/counter` submits its form by htmx;
`LanesTests/Csrf.lean` has the cases of the check.
