/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic
public import Lanes.Web.Html.Htmx
public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Static

/-!
# Forms: the `<Form>` component and `Form.run`

Use it for every HTML form and every form a handler reads:

- render it with `<Form route={…} csrf={…}>`, which takes its method and action from the typed
  route and must say how its submit passes the sub-router's CSRF check (`Form.Csrf`: `.token t
  r.csrf` under a cookie session, `.originOnly` without one), and adds the `_method` field for
  `PUT`, `PATCH` and `DELETE`;
- read the fields with a `Form.Parser` (`Form.required`, `Form.nat`, `Form.int64`,
  `Form.parse field f`, `Form.checkbox`, `Form.check`) run by `Form.run`, which gives the typed
  value or every field's error at once, with what was submitted (`Form.Data`);
- answer an invalid submit `422` with the form rendered again, each error beside its field
  (`Form.fieldError`, `Form.Data.value`);
- give a page htmx with `Hx.Head` in its `<head>` and `Hx.script` among its assets
  (`docs/FORMS.md`).

Instead of: a `<form>` with its action and method written by hand, a hidden CSRF field of your
own, reading `request.form` field by field, or stopping at the first invalid field.

## The parts

Typed HTML forms and pure field validation (Ecto-changeset style, matching `Environment.Reader`).
`Form.run` parses a request's form fields, collects every field-level error without stopping at the
first, and preserves submitted values in `Form.Data` so a view can re-render the form with inline
errors. The component `Form` is the `<form>` for a typed `Http.Route`: a route that is not `GET`
must say how its submit passes the CSRF check (`Form.Csrf`). `Hx.Head` and `Hx.script` give a page
htmx, with the session's token sent in a header.
-/

@[expose] public section

namespace Lanes.Http

/-- The form field and the request header a sub-router reads a form's CSRF token from
(`defaultCheckCsrf`). Its `AuthScheme` names them (`AuthScheme.csrf`) and hands them to each of its
handlers (`Ctx.csrf`), whose pages give them to their forms and `Hx.Head` with the token
(`Form.Csrf.token`): a page sends its token where the sub-router that serves it reads it. -/
structure CsrfNames where
  field : String := "csrf"
  header : String := "x-csrf-token"
  deriving DecidableEq, Repr

end Lanes.Http

namespace Lanes.Form

open Lanes.Http

/-- Submitted form values and accumulated field-level validation errors. -/
structure Data where
  values : List (String × String) := []
  errors : List (String × String) := []
  deriving DecidableEq, Repr

namespace Data

def ofRequest (r : Request) : Data :=
  { values := r.form }

def ofFields (fields : List (String × String)) : Data :=
  { values := fields }

/-- The first submitted value of `field`, or `""` if absent (for repopulating inputs on error). -/
def value (d : Data) (field : String) : String :=
  (d.values.lookup field).getD ""

/-- All submitted values of `field` in submission order (for `<select multiple>` and checkbox
groups). -/
def all (d : Data) (field : String) : List String :=
  d.values.filterMap fun (k, v) => if k == field then some v else none

/-- Whether `val` is among the submitted values of `field`. -/
def hasValue (d : Data) (field val : String) : Bool :=
  (d.all field).contains val

/-- The first validation error recorded on any field, if any. -/
def firstError? (d : Data) : Option String :=
  (d.errors.head?).map (·.2)

/-- The first validation error recorded for `field`, if any. -/
def error? (d : Data) (field : String) : Option String :=
  d.errors.lookup field

/-- All validation errors recorded for `field`, in order. -/
def errorsFor (d : Data) (field : String) : List String :=
  d.errors.filterMap fun (k, m) => if k == field then some m else none

/-- Record an error on `field`. -/
def addError (d : Data) (field message : String) : Data :=
  { d with errors := d.errors ++ [(field, message)] }

@[simp] theorem addError_values (d : Data) (field message : String) :
    (d.addError field message).values = d.values := rfl

/-- Whether no validation errors have been recorded. -/
def valid (d : Data) : Bool :=
  d.errors.isEmpty

/-- `Data.ofRequest` looks up the same first field value as `Request.field?`. -/
theorem lookup_ofRequest (r : Request) (field : String) :
    (ofRequest r).values.lookup field = r.field? field := by
  simp only [ofRequest, Request.field?]
  induction r.form with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : field = k
    · subst h; simp [List.lookup, List.find?]
    · simp [List.lookup, List.find?, beq_false_of_ne h, beq_false_of_ne (Ne.symm h), ih]

end Data

/-- Pure form parser that accumulates field errors in `Data` without fabricating `Inhabited`
defaults. Applicative composition (`<$>`, `<*>`) evaluates both sides so every field error is
collected in one pass; monadic `do` notation supports dependent checks. -/
structure Parser (α : Type) where
  run : Data → Option α × Data

instance : Monad Parser where
  pure a := ⟨fun d => (some a, d)⟩
  map f p := ⟨fun d => let (oa, d') := p.run d; (oa.map f, d')⟩
  seq pf pa := ⟨fun d =>
    let (of, d1) := pf.run d
    let (oa, d2) := (pa ()).run d1
    match of, oa with
    | some f, some a => (some (f a), d2)
    | _, _ => (none, d2)⟩
  seqLeft pa pb := ⟨fun d =>
    let (oa, d1) := pa.run d
    let (ob, d2) := (pb ()).run d1
    match oa, ob with
    | some a, some _ => (some a, d2)
    | _, _ => (none, d2)⟩
  seqRight pa pb := ⟨fun d =>
    let (oa, d1) := pa.run d
    let (ob, d2) := (pb ()).run d1
    match oa, ob with
    | some _, some b => (some b, d2)
    | _, _ => (none, d2)⟩
  bind pa f := ⟨fun d =>
    let (oa, d1) := pa.run d
    match oa with
    | some a => (f a).run d1
    | none => (none, d1)⟩

/-- Run `p` without short-circuiting a `do` block on failure, keeping any recorded errors in `Data`. -/
def attempt {α : Type} (p : Parser α) : Parser (Option α) :=
  ⟨fun d =>
    let (oa, d') := p.run d
    (some oa, d')⟩

/-- Fail without adding an error (useful after `attempt` when an earlier field already failed). -/
def fail {α : Type} : Parser α :=
  ⟨fun d => (none, d)⟩

/-- Fail and record `why` on `field`. -/
def failOn {α : Type} (field why : String) : Parser α :=
  ⟨fun d => (none, d.addError field why)⟩

/-- Read an optional text field, trimmed of surrounding ASCII whitespace. -/
def optional (field : String) : Parser (Option String) :=
  ⟨fun d =>
    match d.values.lookup field with
    | none => (some none, d)
    | some s =>
      let trimmed := s.trimAscii.toString
      (some (if trimmed.isEmpty then none else some trimmed), d)⟩

/-- Read a required text field as submitted (even if empty), recording `why` on `field` if absent. -/
def present (field : String) (why : String := "is required") : Parser String :=
  ⟨fun d =>
    match d.values.lookup field with
    | some s => (some s, d)
    | none => (none, d.addError field why)⟩

/-- Read a required non-empty text field, recording an error on `field` if missing or blank. -/
def required (field : String) (why : String := "is required") : Parser String :=
  ⟨fun d =>
    match d.values.lookup field with
    | some s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then (none, d.addError field why)
      else (some trimmed, d)
    | none => (none, d.addError field why)⟩

/-- Read a required non-empty text field without trimming whitespace (safe for passwords). -/
def requiredRaw (field : String) (why : String := "is required") : Parser String :=
  ⟨fun d =>
    match d.values.lookup field with
    | some s =>
      if s.isEmpty then (none, d.addError field why)
      else (some s, d)
    | none => (none, d.addError field why)⟩

/-- Parse a required field with `f` without trimming whitespace, recording `why` on `field` if
missing or `none`. -/
def parseOption {α : Type} (field : String) (f : String → Option α)
    (why : String := "is invalid") : Parser α :=
  ⟨fun d =>
    match (d.values.lookup field).bind f with
    | some a => (some a, d)
    | none => (none, d.addError field why)⟩

/-- Parse a required field with `f`, recording `f`'s error message on `field` if it fails. Works
for any type `α`, including refined and proof-carrying domain types without `Inhabited`. -/
def parse {α : Type} (field : String) (f : String → Except String α)
    (missing : String := "is required") : Parser α :=
  ⟨fun d =>
    match d.values.lookup field with
    | none => (none, d.addError field missing)
    | some s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then (none, d.addError field missing)
      else match f trimmed with
        | .ok a => (some a, d)
        | .error why => (none, d.addError field why)⟩

/-- Parse a required field with `f` without trimming whitespace. -/
def parseRaw {α : Type} (field : String) (f : String → Except String α)
    (missing : String := "is required") : Parser α :=
  ⟨fun d =>
    match d.values.lookup field with
    | none => (none, d.addError field missing)
    | some s =>
      if s.isEmpty then (none, d.addError field missing)
      else match f s with
        | .ok a => (some a, d)
        | .error why => (none, d.addError field why)⟩

/-- Parse an optional field with `f`: missing or blank yields `none`; present values are validated
with `f`. -/
def parseOptional {α : Type} (field : String) (f : String → Except String α) :
    Parser (Option α) :=
  ⟨fun d =>
    match d.values.lookup field with
    | none => (some none, d)
    | some s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then (some none, d)
      else match f trimmed with
        | .ok a => (some (some a), d)
        | .error why => (none, d.addError field why)⟩

/-- Read all submitted values of `field` in order, trimming whitespace and dropping blank entries. -/
def all (field : String) : Parser (List String) :=
  ⟨fun d =>
    let xs := (d.all field).filterMap fun s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then none else some trimmed
    (some xs, d)⟩

/-- Read all submitted values of `field` in order without trimming or dropping blanks. -/
def allRaw (field : String) : Parser (List String) :=
  ⟨fun d => (some (d.all field), d)⟩

/-- Read a multi-valued field requiring at least one non-blank value. -/
def requiredAll (field : String) (why : String := "is required") : Parser (List String) :=
  ⟨fun d =>
    let xs := (d.all field).filterMap fun s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then none else some trimmed
    if xs.isEmpty then (none, d.addError field why) else (some xs, d)⟩

/-- Parse every non-blank submitted value of `field` with `f`, recording an error on `field` for
each invalid entry. Succeeds with `[]` if `field` was not submitted. -/
def parseAll {α : Type} (field : String) (f : String → Except String α) : Parser (List α) :=
  ⟨fun d =>
    let raw := (d.all field).filterMap fun s =>
      let trimmed := s.trimAscii.toString
      if trimmed.isEmpty then none else some trimmed
    let (rev, d', ok) := raw.foldl (init := ([], d, true)) fun (acc, d, ok) s =>
      match f s with
      | .ok a => (a :: acc, d, ok)
      | .error why => (acc, d.addError field why, false)
    (if ok then some rev.reverse else none, d')⟩

/-- Parse a required `Nat` field. -/
def nat (field : String) (why : String := "must be a whole number") : Parser Nat :=
  parse field fun s => match s.toNat? with | some n => .ok n | none => .error why

/-- Parse a required `Int64` field, rejecting values outside `[Int64.minValue, Int64.maxValue]`. -/
def int64 (field : String) (why : String := "must be an integer") : Parser Int64 :=
  parse field fun s =>
    match s.toInt? with
    | some n =>
      if Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt then .ok (Int64.ofInt n)
      else .error why
    | none => .error why

/-- Parse a required non-negative `Int64` field (`0 ≤ n ≤ Int64.maxValue`), distinguishing
non-numeric input (`whyInvalid`) from out-of-range integers (`whyRange`). -/
def nonNegInt64 (field : String) (whyInvalid : String := "must be an integer")
    (whyRange : String := "is out of range") : Parser Int64 :=
  ⟨fun d =>
    match d.values.lookup field with
    | none => (none, d.addError field whyInvalid)
    | some s =>
      let trimmed := s.trimAscii.toString
      match trimmed.toInt? with
      | some n =>
        if 0 ≤ n && n ≤ Int64.maxValue.toInt then (some (Int64.ofInt n), d)
        else (none, d.addError field whyRange)
      | none => (none, d.addError field whyInvalid)⟩

/-- Parse a checkbox field (`"on"`, `"true"`, `"1"`, `"yes"` → `true`, absent or other → `false`).
Checks all submitted values for `field` so a hidden `"0"` fallback paired with a checked `"1"`
checkbox evaluates to `true`. -/
def checkbox (field : String) : Parser Bool :=
  ⟨fun d =>
    let isChecked := (d.all field).any fun s =>
      match s.toLower with
      | "on" | "true" | "1" | "yes" => true
      | _ => false
    (some isChecked, d)⟩

/-- Record a validation error on `field` unless `ok` holds. -/
def check (field : String) (ok : Bool) (why : String) : Parser Unit :=
  ⟨fun d => (some (), if ok then d else d.addError field why)⟩

/-! ### What each parser reads, as its `run`: the lemmas a proof about a form uses. -/

@[simp] theorem Parser.pure_run {α : Type} (a : α) (d : Data) :
    (pure a : Parser α).run d = (some a, d) := rfl

@[simp] theorem Parser.bind_run {α β : Type} (p : Parser α) (f : α → Parser β) (d : Data) :
    (p >>= f).run d = match p.run d with
      | (some a, d1) => (f a).run d1
      | (none, d1) => (none, d1) := by
  show (match p.run d with | (oa, d1) => match oa with | some a => (f a).run d1 | none => (none, d1)) = _
  rcases p.run d with ⟨_ | _, _⟩ <;> rfl

theorem present_run (field why : String) (d : Data) :
    (present field why).run d = match d.values.lookup field with
      | some s => (some s, d)
      | none => (none, d.addError field why) := rfl

theorem parseRaw_run {α : Type} (field : String) (f : String → Except String α) (missing : String)
    (d : Data) :
    (parseRaw field f missing).run d = match d.values.lookup field with
      | none => (none, d.addError field missing)
      | some s =>
        if s.isEmpty then (none, d.addError field missing)
        else match f s with
          | .ok a => (some a, d)
          | .error why => (none, d.addError field why) := rfl

@[simp] theorem check_run (field : String) (ok : Bool) (why : String) (d : Data) :
    (check field ok why).run d = (some (), if ok then d else d.addError field why) := rfl

/-- A checkbox always yields a value and records no error. -/
theorem checkbox_run_fst (field : String) (d : Data) : ∃ b, (checkbox field).run d = (some b, d) :=
  ⟨_, rfl⟩

/-- Run `p` on `data`: returns `.ok a` iff `p` produced a value and zero errors were recorded,
else `.error data'` carrying all submitted values and every recorded error for re-rendering. -/
def runData {α : Type} (p : Parser α) (data : Data) : Except Data α :=
  match p.run data with
  | (some a, final) => if final.valid then .ok a else .error final
  | (none, final) => .error final

/-- Run `p` on `request`'s form fields. Use it instead of reading `request.form` field by field, or
stopping at the first invalid field. -/
def run {α : Type} (p : Parser α) (request : Request) : Except Data α :=
  runData p (Data.ofRequest request)

/-- Run `p` on `request`'s form fields, returning the first recorded error message on failure. -/
def runFirst {α : Type} (p : Parser α) (request : Request)
    (fallback : String := "invalid form") : Except String α :=
  (run p request).mapError fun d => d.firstError?.getD fallback

/-! ## HTML form helpers -/

/-- Uppercase HTTP method name for a `_method` override field (`PUT`, `PATCH`, `DELETE`), or
`none` for methods HTML `<form>` supports natively. -/
def methodOverride? : Method → Option String
  | .put => some "PUT"
  | .patch => some "PATCH"
  | .delete => some "DELETE"
  | _ => none

/-- Resolve a plain HTML form's `_method` override (`PUT`, `PATCH`, `DELETE`) on a `POST` request
carrying a form body (`req.isFormBody`). Non-`POST` requests, non-form bodies, and unknown values
are left unchanged so `GET` or non-form payloads can never be promoted to a mutating method. -/
def overrideMethod (req : Request) (field : String := "_method") : Method :=
  if req.method != .post || !req.isFormBody then req.method
  else
    match (req.form.lookup field).map String.toUpper with
    | some "PUT" => .put
    | some "PATCH" => .patch
    | some "DELETE" => .delete
    | _ => req.method

/-- Render an inline field error `<span class="error">…</span>`, or `Html.empty` when none. Use it
instead of rendering a field's error by hand. -/
def fieldError (d : Data) (field : String) : Html :=
  match d.error? field with
  | some msg => .element "span" [⟨"class", some "error"⟩, ⟨"role", some "alert"⟩] [.text msg]
  | none => .empty

/-- How a form's submit, or a page's htmx requests, pass the CSRF check of the sub-router that
serves them (`Http.defaultCheckCsrf`). -/
inductive Csrf where
  /-- The token of the session the page is rendered for (`AuthenticatedAs.csrfToken`,
  `Auth.formToken`): what a sub-router with cookie sessions checks, beside the `Origin`. `names`
  are the field and header that sub-router reads it from, which it hands the handler rendering the
  page (`Http.Ctx.csrf`): `.token t r.csrf`. -/
  | token (value : String) (names : Http.CsrfNames)
  /-- No token. The submit passes on its `Origin` alone, which is all a sub-router checks of a
  request with no session; with a cookie session it is refused `403`. -/
  | originOnly
  deriving DecidableEq, Repr

/-- The CSRF argument of a form for `route`. It is `Csrf`; naming the route lets `Form` fill the
argument in for a `GET` route and for no other. -/
abbrev Csrf.For {α β : Type} (_route : Route α β) : Type := Csrf

/-- The argument of a form for a `GET` route, which renders no token: a `GET` form's fields go
into the URL. -/
def Csrf.ofGet {α β : Type} (route : Route α β) (_h : route.method = .get) : Csrf.For route :=
  .originOnly

/-- The token to send, when there is one, with the field and header it is sent in. -/
def Csrf.token? : Csrf → Option (String × Http.CsrfNames)
  | .token value names => some (value, names)
  | .originOnly => none

/-- `runData` succeeds with `a` only when no validation errors were recorded. -/
theorem runData_ok_valid {α : Type} {p : Parser α} {data : Data} {a : α}
    (h : runData p data = .ok a) : (p.run data).2.valid = true := by
  simp only [runData] at h
  cases hr : p.run data with
  | mk oa final =>
    simp only [hr] at h ⊢
    cases oa with
    | none => simp at h
    | some v =>
      by_cases hv : final.valid = true
      · exact hv
      · simp [hv] at h

/-- `runData` succeeds with `a` only when `p` produced `some a`. -/
theorem runData_ok_some {α : Type} {p : Parser α} {data : Data} {a : α}
    (h : runData p data = .ok a) : (p.run data).1 = some a := by
  simp only [runData] at h
  cases hr : p.run data with
  | mk oa final =>
    simp only [hr] at h ⊢
    cases oa with
    | none => simp at h
    | some v =>
      by_cases hv : final.valid = true
      · simp [hv] at h
        exact congrArg some h
      · simp [hv] at h

/-- `overrideMethod` never changes a non-`POST` request's HTTP method. -/
theorem overrideMethod_nonPost {req : Request} (h : req.method ≠ .post) (field : String := "_method") :
    overrideMethod req field = req.method := by
  have hne : (req.method != .post) = true := by
    cases hm : req.method <;> simp_all
  simp [overrideMethod, hne]

/-- `overrideMethod` never changes a request's HTTP method when the body is not a form. -/
theorem overrideMethod_nonForm {req : Request} {field : String} (h : req.isFormBody = false) :
    overrideMethod req field = req.method := by
  simp [overrideMethod, h]

end Lanes.Form

namespace Lanes

open Lanes.Http

/-- The `<form>` for a typed `route`: `<Form route={Routes.say} csrf={.token t r.csrf}>…</Form>` in
a template. It is the one way to write a form that targets a route.

- `path` gives the route's path parameters, and is left out when it has none.
- `csrf` is required unless the route is `GET`: leaving it out does not compile. `.token t r.csrf`
  renders the hidden field `Http.defaultCheckCsrf` reads, under the name the sub-router of the
  handler `r` reads it by (`Http.Ctx.csrf`); `.originOnly` renders none.
- `id` is the form's `Html.Id`; other attributes are spliced, as on a tag:
  `{Hx.target (.id outId)}`.
- It is a plain form: `method` and `action`, with a hidden `_method` field for `PUT`, `PATCH`
  and `DELETE` (`Form.overrideMethod`).
- With `htmx` it also has `Hx.request route path`, which htmx (`Hx.script`) submits it by; where
  the script did not load it is still the plain form. htmx sends the fields of a `DELETE` in the
  URL, so an htmx `DELETE` form also has `hx-params`, which keeps the token and `_method` fields
  out of htmx's request; `Hx.script` sends the token in a header, read from the field that the
  form's `data-lanes-csrf-field` names, which a form with a token renders, so an `Hx.request`
  element in a form without `htmx` sends it too. The header is the token's (`data-lanes-csrf-header`
  when it is not the default). Both names come with the token from the sub-router
  (`Http.CsrfNames`), so a form sends its token where that sub-router reads it. -/
def Form {α β : Type} (route : Route α β) (path : α := by exact ())
    (csrf : Form.Csrf.For route := by
      first
        | exact Lanes.Form.Csrf.ofGet _ (by decide)
        | fail "this form needs `csrf={.token t r.csrf}`, or `csrf={.originOnly}` where no session is checked: its route is not GET, or `decide` does not show that it is")
    (htmx : Bool := false) (id : Option Html.Id := none) (attrs : List Html.Attr := [])
    (children : List Html := []) (methodField : String := "_method") : Html :=
  let method := route.method
  let hidden (name value : String) : Html :=
    .element "input" [⟨"type", some "hidden"⟩, ⟨"name", some name⟩, ⟨"value", some value⟩] []
  let plainAttrs : List Html.Attr :=
    [⟨"method", some (if method == .get then "get" else "post")⟩, ⟨"action", some (route.link path)⟩]
  let token? := if method == .get then none else csrf.token?
  let override? := Form.methodOverride? method
  -- htmx sends the fields of a `DELETE` in the URL, where a token would reach logs and history:
  -- `hx-params` keeps the two hidden fields out of its request, and `Hx.script` sends the token.
  let hiddenNames := (token?.map (·.2.field)).toList ++ (override?.map fun _ => methodField).toList
  let hxAttrs : List Html.Attr :=
    if !htmx then []
    else Hx.request route path ++
      (if method == .delete && !hiddenNames.isEmpty
        then [⟨"hx-params", some s!"not {",".intercalate hiddenNames}"⟩] else [])
  -- `Hx.script` reads the token of an htmx request in the form, the form's own or an
  -- `Hx.request` element's in it, from the field this attribute names.
  let fieldAttrs : List Html.Attr :=
    match token? with
    | none => []
    | some (_, names) =>
      ⟨"data-lanes-csrf-field", some names.field⟩ ::
        (if names.header.toLower == "x-csrf-token" then []
          else [⟨"data-lanes-csrf-header", some names.header⟩])
  let csrfNodes := (token?.map fun (value, names) => hidden names.field value).toList
  let methodNodes := (override?.map (hidden methodField)).toList
  .element "form" ((id.map fun v => (⟨"id", some v.name⟩ : Html.Attr)).toList ++ plainAttrs ++ hxAttrs ++
      fieldAttrs ++ attrs)
    (csrfNodes ++ methodNodes ++ children)

namespace Hx

/-- htmx 2.0.11 (`htmx.min.js`, vendored, Zero-Clause BSD) followed by the lines of
`htmx-lanes.js`: htmx evaluates no attribute as script and runs no `<script>` it swaps in, swaps
in a `422` (a form answered with its errors), and sends the CSRF token of the page (`Hx.Head`), or
else of the field that the form's `data-lanes-csrf-field` names, in the header its sub-router reads
(`Http.CsrfNames`) with each request that is not a `GET`. An application
that uses `Hx.request` or `<Form … htmx>` serves it from a `.static` endpoint. -/
def script : Static.Asset :=
  Static.Asset.ofText ["_lanes", "htmx.js"] ((include_str "htmx.min.js") ++ (include_str "htmx-lanes.js"))
    "text/javascript; charset=utf-8"

/-- Where `Hx.script` is served, for a proof about a router that serves it. -/
@[simp] theorem script_path : script.path = ["_lanes", "htmx.js"] := rfl

/-- What a page that uses htmx has in its `<head>`: the session's CSRF token for `Hx.script` to
send, when there is one, with the header its sub-router reads it from when that is not the
default, and `Hx.script` itself. `csrf` is the value the page's forms take. An htmx element that is
in no form has no other way to send the token. -/
def Head (csrf : Form.Csrf) : Html :=
  .fragment ((csrf.token?.map fun (value, names) =>
      let header : List Html.Attr :=
        if names.header.toLower == "x-csrf-token" then [] else [⟨"data-header", some names.header⟩]
      Html.element "meta" ([⟨"name", some "csrf-token"⟩, ⟨"content", some value⟩] ++ header) []).toList
    ++ [.element "script" [⟨"src", some script.url⟩, ⟨"defer", some "defer"⟩] []])

end Hx

end Lanes

