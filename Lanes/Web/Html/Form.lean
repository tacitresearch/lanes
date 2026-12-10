/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic
public import Lanes.Web.Html.Htmx
public import Lanes.Web.Http.Route

/-!
Typed HTML forms and pure field validation (Ecto-changeset style, matching `Environment.Reader`).
`Form.run` parses a request's form fields, collects every field-level error without stopping at the
first, and preserves submitted values in `Form.Data` so a view can re-render the form with inline
errors. `Form.form` builds a `<form>` for a typed `Http.Route` and injects the CSRF hidden input
automatically when given a token.
-/

@[expose] public section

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

/-- Run `p` on `data`: returns `.ok a` iff `p` produced a value and zero errors were recorded,
else `.error data'` carrying all submitted values and every recorded error for re-rendering. -/
def runData {α : Type} (p : Parser α) (data : Data) : Except Data α :=
  match p.run data with
  | (some a, final) => if final.valid then .ok a else .error final
  | (none, final) => .error final

/-- Run `p` on `request`'s form fields. -/
def run {α : Type} (p : Parser α) (request : Request) : Except Data α :=
  runData p (Data.ofRequest request)

/-- Run `p` on `request`'s form fields, returning the first recorded error message on failure. -/
def runFirst {α : Type} (p : Parser α) (request : Request)
    (fallback : String := "invalid form") : Except String α :=
  (run p request).mapError fun d => d.firstError?.getD fallback

/-! ## HTML form helpers -/

/-- Hidden CSRF token `<input>` matching `Auth.checkForm`. -/
def csrfField (token : String) (name : String := "csrf") : Html :=
  .element "input" [⟨"type", some "hidden"⟩, ⟨"name", some name⟩, ⟨"value", some token⟩] []

/-- Uppercase HTTP method name for a `_method` override field (`PUT`, `PATCH`, `DELETE`), or
`none` for methods HTML `<form>` supports natively. -/
def methodOverride? : Method → Option String
  | .put => some "PUT"
  | .patch => some "PATCH"
  | .delete => some "DELETE"
  | _ => none

/-- Hidden HTTP method override `<input>` for plain HTML `PUT`/`PATCH`/`DELETE` forms. -/
def methodField (method : String) (name : String := "_method") : Html :=
  .element "input" [⟨"type", some "hidden"⟩, ⟨"name", some name⟩, ⟨"value", some method⟩] []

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

/-- Render an inline field error `<span class="error">…</span>`, or `Html.empty` when none. -/
def fieldError (d : Data) (field : String) : Html :=
  match d.error? field with
  | some msg => .element "span" [⟨"class", some "error"⟩, ⟨"role", some "alert"⟩] [.text msg]
  | none => .empty

/-- Build a `<form>` targeting a typed `route` (`Route α β`), automatically
setting `method`/`action` (or `Hx.request` when `htmx := true`), prepending `csrfField` on non-`GET`
routes when `csrf` is provided (never on `GET`, which would leak tokens into URLs/logs/history), and
adding a hidden `_method` input for `PUT`/`PATCH`/`DELETE` routes when `htmx := false`. -/
def form {α β : Type} (route : Route α β) (a : α) (csrf : Option String := none)
    (htmx : Bool := false) (attrs : List Html.Attr := []) (children : List Html := [])
    (csrfField : String := "csrf") (methodField : String := "_method") : Html :=
  let m := route.method
  let methodStr := match m with | .get => "get" | _ => "post"
  let targetAttrs :=
    if htmx then Hx.request route a
    else [⟨"method", some methodStr⟩, ⟨"action", some (route.link a)⟩]
  let csrfNodes :=
    if m == .get then []
    else (csrf.map fun t => Lanes.Form.csrfField t csrfField).toList
  let methodNodes :=
    if htmx then []
    else ((methodOverride? m).map fun mv => Lanes.Form.methodField mv methodField).toList
  .element "form" (targetAttrs ++ attrs) (csrfNodes ++ methodNodes ++ children)

/-- Allows `<form route={Routes.increment}>` in HTML templates, expanding to `method` and `action`. -/
instance {β : Type} : ToAttr (Route Unit β) where
  toAttr _ route :=
    let methodStr := match route.method with | .get => "get" | _ => "post"
    [⟨"method", some methodStr⟩, ⟨"action", some (route.link ())⟩]

/-- Allows `<form route={(Routes.delete, id)}>` in HTML templates for parameterized routes. -/
instance {α β : Type} : ToAttr (Route α β × α) where
  toAttr _ pair :=
    let methodStr := match pair.1.method with | .get => "get" | _ => "post"
    [⟨"method", some methodStr⟩, ⟨"action", some (pair.1.link pair.2)⟩]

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
