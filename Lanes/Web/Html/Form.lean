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

/-- The submitted value of `field`, or `""` if absent (for repopulating inputs on error). -/
def value (d : Data) (field : String) : String :=
  (d.values.lookup field).getD ""

/-- The first validation error recorded for `field`, if any. -/
def error? (d : Data) (field : String) : Option String :=
  d.errors.lookup field

/-- Record an error on `field`. -/
def addError (d : Data) (field message : String) : Data :=
  { d with errors := d.errors ++ [(field, message)] }

/-- Whether no validation errors have been recorded. -/
def valid (d : Data) : Bool :=
  d.errors.isEmpty

end Data

/-- Pure form parser that accumulates every field error in `Data` (using stand-in defaults on
missing/invalid fields so later fields are still checked) and succeeds only when `Data.valid`. -/
abbrev Parser := StateM Data

/-- Read an optional text field, trimmed of surrounding ASCII whitespace. -/
def optional (field : String) : Parser (Option String) := do
  let d ← get
  match d.values.lookup field with
  | none => return none
  | some s =>
    let trimmed := s.trimAscii.toString
    return if trimmed.isEmpty then none else some trimmed

/-- Read a required non-empty text field, recording an error on `field` if missing or blank. -/
def required (field : String) (why : String := "is required") : Parser String := do
  let d ← get
  match d.values.lookup field with
  | some s =>
    let trimmed := s.trimAscii.toString
    if trimmed.isEmpty then
      modify (·.addError field why)
      return ""
    else return trimmed
  | none =>
    modify (·.addError field why)
    return ""

/-- Read a required non-empty text field without trimming whitespace (safe for passwords). -/
def requiredRaw (field : String) (why : String := "is required") : Parser String := do
  let d ← get
  match d.values.lookup field with
  | some s =>
    if s.isEmpty then
      modify (·.addError field why)
      return ""
    else return s
  | none =>
    modify (·.addError field why)
    return ""

/-- Parse a required field with `f`, recording `f`'s error message on `field` if it fails. -/
def parse {α : Type} [Inhabited α] (field : String) (f : String → Except String α)
    (missing : String := "is required") : Parser α := do
  let raw ← required field missing
  if raw.isEmpty then return default
  match f raw with
  | .ok a => return a
  | .error why =>
    modify (·.addError field why)
    return default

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

/-- Parse a checkbox field (`"on"`, `"true"`, `"1"`, `"yes"` → `true`, absent or other → `false`). -/
def checkbox (field : String) : Parser Bool := do
  let d ← get
  return match (d.values.lookup field).map String.toLower with
    | some "on" | some "true" | some "1" | some "yes" => true
    | _ => false

/-- Record a validation error on `field` unless `ok` holds. -/
def check (field : String) (ok : Bool) (why : String) : Parser Unit := do
  unless ok do modify (·.addError field why)

/-- Run `p` on `data`: returns `.ok a` iff zero errors were recorded, else `.error data'` carrying
all submitted values and every recorded error for re-rendering. -/
def runData {α : Type} (p : Parser α) (data : Data) : Except Data α :=
  let (a, final) := p.run data
  if final.valid then .ok a else .error final

/-- Run `p` on `request`'s form fields. -/
def run {α : Type} (p : Parser α) (request : Request) : Except Data α :=
  runData p (Data.ofRequest request)

/-! ## HTML form helpers -/

/-- Hidden CSRF token `<input>` matching `Auth.checkForm`. -/
def csrfField (token : String) (name : String := "csrf") : Html :=
  .element "input" [⟨"type", some "hidden"⟩, ⟨"name", some name⟩, ⟨"value", some token⟩] []

/-- Render an inline field error `<span class="error">…</span>`, or `Html.empty` when none. -/
def fieldError (d : Data) (field : String) : Html :=
  match d.error? field with
  | some msg => .element "span" [⟨"class", some "error"⟩, ⟨"role", some "alert"⟩] [.text msg]
  | none => .empty

/-- Build a `<form>` targeting a typed `route`, automatically setting `method`/`action` (or
`Hx.request` when `htmx := true`) and prepending `csrfField` when `csrf` is provided. -/
def form {α : Type} (route : Route α) (a : α) (csrf : Option String := none)
    (htmx : Bool := false) (attrs : List Html.Attr := []) (children : List Html := [])
    (csrfField : String := "csrf") : Html :=
  let methodStr := match route.method with | .get => "get" | _ => "post"
  let targetAttrs :=
    if htmx then Hx.request route a
    else [⟨"method", some methodStr⟩, ⟨"action", some (route.link a)⟩]
  let csrfNodes := (csrf.map fun t => Lanes.Form.csrfField t csrfField).toList
  .element "form" (targetAttrs ++ attrs) (csrfNodes ++ children)

/-- `runData` succeeds with `a` only when no validation errors were recorded. -/
theorem runData_ok_valid {α : Type} {p : Parser α} {data : Data} {a : α}
    (h : runData p data = .ok a) : (p.run data).2.valid = true := by
  simp only [runData] at h
  cases hr : p.run data with
  | mk v final =>
    simp only [hr] at h ⊢
    by_cases hv : final.valid = true
    · exact hv
    · simp [hv] at h

end Lanes.Form
