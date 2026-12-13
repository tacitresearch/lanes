/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret

/-!
# The environment

What a process is told at start in its environment variables, as a platform model, and a typed
reader that turns them into the application's `Config` once.

The model is `Vars`: any list of variables and values. A variable set to the empty text counts
as unset, as most programs read it.

A `Reader` says which variables it reads, how each is parsed, and its default. Written with `do`,
it goes on past a variable it cannot read, with a stand-in value, so `read` gives every problem
at once (`run_bind`), not the first. No run gives a stand-in out: a `Result` holds the value or
the problems, never both (`problems_eq_nil_iff`), so a key that was not read is no key. A variable read as a `Secret` never has its value in a
problem (`secret_problems`), and a `Secret` prints as `<secret>`. A signing key is read by `key`
or `key?`, and secret bytes that are no key by `secretBytes` or `secretBytes?`, which refuse a
value shorter than 32 bytes without showing it (`key_problems`, `secretBytes_problems`). A reader reads only the
variables it asks for (`run_congr`), so a test, or the checker, runs an application under each
of several configurations by giving each its `Vars`; `describe` lists what it asks for, with each
variable's text and default, for a deploy's documentation or `--help`. `Environment.load`
(`Lanes/Runtime/IO/Environment.lean`) runs a reader on the process's environment.

A problem found with a stand-in value in hand may be followed by others that the stand-in
caused, where a later variable is read only because of an earlier one's value.
-/

@[expose] public section

namespace Lanes.Environment

/-- What the environment holds: each variable with its value. The first of a name counts. -/
abbrev Vars := List (String × String)

/-- A variable's value as a reader sees it: none when it is empty. -/
def present (value : Option String) : Option String :=
  value.filter (!·.isEmpty)

/-- The value of `name`, unless it is unset or empty. -/
def Vars.get (vars : Vars) (name : String) : Option String :=
  present (vars.lookup name)

/-- A variable a reader asks for, as `describe` lists it. -/
structure Var where
  name : String
  doc : String := ""
  /-- The value used when it is unset, as text; `none` when there is none. -/
  default : Option String := none
  required : Bool := false
  secret : Bool := false
  deriving DecidableEq, Repr

/-- Why a variable could not be read. A secret's value, and what its parser said of it, are
never kept. -/
inductive Why where
  | unset
  | invalid (value why : String)
  /-- A secret's value was refused. -/
  | hidden
  /-- A secret's value has fewer bytes than `least`. -/
  | short (least : Nat)
  /-- A check over values already read (`check`). -/
  | refused (why : String)
  deriving DecidableEq, Repr

structure Problem where
  name : String
  why : Why
  deriving DecidableEq, Repr

def Problem.render (p : Problem) : String :=
  match p.why with
  | .unset => s!"{p.name} is not set"
  | .invalid value why => s!"{p.name}={value.quote}: {why}"
  | .hidden => s!"{p.name}: the value is not valid (a secret, not shown)"
  | .short least => s!"{p.name}: shorter than {least} bytes (a secret, not shown)"
  | .refused why => s!"{p.name}: {why}"

/-- A reader of the environment, as data: what it asks, and what it does with each answer. -/
inductive Reader (α : Type) where
  | pure (a : α)
  | ask (v : Var) (k : Option String → Reader α)
  | problem (p : Problem) (next : Reader α)

namespace Reader

variable {α β : Type}

def bind : Reader α → (α → Reader β) → Reader β
  | .pure a, f => f a
  | .ask v k, f => .ask v fun s => (k s).bind f
  | .problem p next, f => .problem p (next.bind f)

instance : Monad Reader where
  pure := .pure
  bind := bind

/-- A run as it is made: every problem in the order found, every variable asked, and a value
that is a stand-in where there is a problem. It does not leave this module. -/
private structure Raw (α : Type) where
  value : α
  problems : List Problem
  asked : List Var

private def rawIn {m : Type → Type} [Monad m] (get : String → m (Option String)) :
    Reader α → m (Raw α)
  | .pure a => return { value := a, problems := [], asked := [] }
  | .ask v k => do
    let r ← rawIn get (k (← get v.name))
    return { r with asked := v :: r.asked }
  | .problem p next => do
    let r ← rawIn get next
    return { r with problems := p :: r.problems }

/-- What a run gave: the value, or every problem in the order found, and every variable asked.
There is no value beside a problem, so a stand-in the reader went on with is never given out. -/
structure Result (α : Type) where
  outcome : Except (List Problem) α
  asked : List Var

/-- The problems of a run: none when it gave a value. -/
def Result.problems (res : Result α) : List Problem :=
  match res.outcome with
  | .ok _ => []
  | .error ps => ps

private def Raw.seal (raw : Raw α) : Result α :=
  { outcome := if raw.problems.isEmpty then .ok raw.value else .error raw.problems
    asked := raw.asked }

/-- Run with the answers `get` gives, in any monad: `Id` for the model, `IO` for the process. -/
@[no_expose] def runIn {m : Type → Type} [Monad m] (get : String → m (Option String))
    (r : Reader α) : m (Result α) :=
  return (← rawIn get r).seal

@[no_expose] def run (vars : Vars) (r : Reader α) : Result α :=
  Id.run (r.runIn fun name => vars.get name)

end Reader

/-- The configuration `r` reads from `vars`, or every problem it found. -/
def read {α : Type} (r : Reader α) (vars : Vars) : Except (List Problem) α :=
  (r.run vars).outcome

/-- The variables `r` asks for when none is set: what a deploy may set. -/
def describe {α : Type} (r : Reader α) : List Var :=
  (r.run []).asked

/-- How a variable's text becomes a value, and a value its text, to show a default. -/
class Value (α : Type) where
  parse : String → Except String α
  text : α → String

instance : Value String := ⟨.ok, id⟩

instance : Value Nat where
  parse s := match s.toNat? with
    | some n => .ok n
    | none => .error "not a whole number"
  text := toString

instance : Value Int where
  parse s := match s.toInt? with
    | some n => .ok n
    | none => .error "not an integer"
  text := toString

/-- A TCP port: `0` asks the system to pick one. -/
instance : Value UInt16 where
  parse s := match s.toNat? with
    | some n => if h : n < 65536 then .ok ⟨⟨n, h⟩⟩ else .error "not a port: above 65535"
    | none => .error "not a port"
  text := toString

instance : Value Bool where
  parse s := match s.toLower with
    | "true" | "1" | "yes" | "on" => .ok true
    | "false" | "0" | "no" | "off" => .ok false
    | _ => .error "not one of true, false, 1, 0, yes, no, on, off"
  text b := toString b

/-- Values separated by commas, each trimmed; empty pieces are dropped. -/
instance {α : Type} [Value α] : Value (List α) where
  parse s := ((s.splitOn ",").map (·.trimAscii.toString)).filter (!·.isEmpty) |>.mapM Value.parse
  text xs := ",".intercalate (xs.map Value.text)

/-- One of the names given, each for its value: for an `inductive` of choices, `instance : Value
Mode := .oneOf [("dev", .dev), ("prod", .prod)]`. -/
@[instance_reducible] def Value.oneOf {α : Type} [BEq α] (choices : List (String × α)) : Value α where
  parse s := match choices.lookup s with
    | some a => .ok a
    | none => .error s!"not one of {", ".intercalate (choices.map (·.1))}"
  text a := ((choices.find? (·.2 == a)).map (·.1)).getD ""

open Reader

/-- Record a problem and go on. -/
private def complain (name : String) (why : Why) : Reader Unit :=
  .problem { name, why } (.pure ())

/-- The variable `v` parsed by `parse`, falling back to `v.default` when unset, or `none` when
neither is present (emitting `.unset` when `v.required`) or the value is refused (a problem). A
secret's refused value is a `hidden` problem. -/
def field {α : Type} (v : Var) (parse : String → Except String α) : Reader (Option α) :=
  .ask v fun val =>
    match val.orElse fun _ => v.default with
    | none => if v.required then .problem { name := v.name, why := .unset } (.pure none) else .pure none
    | some s => match parse s with
      | .ok a => .pure (some a)
      | .error why => .problem { name := v.name, why := if v.secret then .hidden else .invalid s why }
          (.pure none)

/-- The variable `name` if it is set. -/
def opt {α : Type} [Value α] (name : String) (doc : String := "") : Reader (Option α) :=
  field { name, doc } Value.parse

/-- The variable `name`, or `default` when it is unset. -/
def get {α : Type} [Value α] (name : String) (default : α) (doc : String := "") : Reader α :=
  return (← field { name, doc, default := some (Value.text default) } Value.parse).getD default

/-- The variable `name`, which must be set. -/
def need {α : Type} [Value α] [Inhabited α] (name : String) (doc : String := "") : Reader α :=
  .ask { name, doc, required := true } fun
    | none => .problem { name, why := .unset } (.pure default)
    | some s => match Value.parse s with
      | .ok a => .pure a
      | .error why => .problem { name, why := .invalid s why } (.pure default)

/-- The secret `name` if it is set. -/
def secret? (name : String) (doc : String := "") : Reader (Option Secret) :=
  field { name, doc, secret := true } fun s => .ok ⟨s⟩

/-- The secret `name`, which must be set. -/
def secret (name : String) (doc : String := "") : Reader Secret :=
  .ask { name, doc, required := true, secret := true } fun
    | none => .problem { name, why := .unset } (.pure default)
    | some s => .pure ⟨s⟩

/-- A stand-in for secret bytes that could not be read, which no run gives out. -/
private def noBytes : Secret.Bytes := ⟨⟨Array.replicate 32 0⟩, by decide⟩

/-- The secret bytes `name` if it is set: the UTF-8 bytes of the variable's text, which must be at
least 32 bytes, as 32 characters of ASCII are. A text is as strong as it is random, so give 32
random bytes in an encoding that is text, such as the 44 characters of `openssl rand -base64 32`.
A shorter value is a problem that says so and does not show it (`secretBytes?_problems`). -/
def secretBytes? (name : String) (doc : String := "") : Reader (Option Secret.Bytes) :=
  .ask { name, doc, secret := true } fun
    | none => .pure none
    | some s =>
      if long : Hmac.Key.bytes_min ≤ s.toUTF8.size then .pure (some ⟨s.toUTF8, long⟩)
      else .problem { name, why := .short Hmac.Key.bytes_min } (.pure none)

/-- The secret bytes `name`, which must be set, read as `secretBytes?` reads them. -/
@[no_expose] def secretBytes (name : String) (doc : String := "") : Reader Secret.Bytes :=
  .ask { name, doc, required := true, secret := true } fun
    | none => .problem { name, why := .unset } (.pure noBytes)
    | some s =>
      if long : Hmac.Key.bytes_min ≤ s.toUTF8.size then .pure ⟨s.toUTF8, long⟩
      else .problem { name, why := .short Hmac.Key.bytes_min } (.pure noBytes)

/-- The signing key `name` if it is set, read as `secretBytes?` reads it: at least 32 bytes of
text. -/
def key? (name : String) (doc : String := "") : Reader (Option Hmac.Key) :=
  (secretBytes? name doc).bind fun bytes => .pure (bytes.map Hmac.Key.ofBytes)

/-- The signing key `name`, which must be set, read as `secretBytes?` reads it. -/
def key (name : String) (doc : String := "") : Reader Hmac.Key :=
  (secretBytes name doc).bind fun bytes => .pure (Hmac.Key.ofBytes bytes)

/-- A problem with `name` unless `ok`: a check across values already read. -/
@[no_expose] def check (ok : Bool) (name why : String) : Reader Unit :=
  if ok then .pure () else complain name (.refused why)

/-! ## What is proved -/

namespace Reader

variable {α β : Type}

private def raw (vars : Vars) (r : Reader α) : Raw α :=
  Id.run (rawIn (fun name => vars.get name) r)

private theorem run_eq (vars : Vars) (r : Reader α) : r.run vars = (raw vars r).seal := rfl

private theorem seal_problems (x : Raw α) : x.seal.problems = x.problems := by
  unfold Raw.seal Result.problems
  cases h : x.problems <;> simp

private theorem raw_ask (vars : Vars) (v : Var) (k : Option String → Reader α) :
    raw vars (.ask v k) =
      { raw vars (k (vars.get v.name)) with asked := v :: (raw vars (k (vars.get v.name))).asked } := rfl

private theorem raw_problem (vars : Vars) (p : Problem) (next : Reader α) :
    raw vars (.problem p next) =
      { raw vars next with problems := p :: (raw vars next).problems } := rfl

private theorem raw_bind (vars : Vars) (r : Reader α) (f : α → Reader β) :
    raw vars (r.bind f) =
      let a := raw vars r
      let b := raw vars (f a.value)
      { value := b.value, problems := a.problems ++ b.problems, asked := a.asked ++ b.asked } := by
  induction r with
  | pure a => rfl
  | ask v k ih => simp [bind, raw_ask, ih]
  | problem p next ih => simp [bind, raw_problem, ih]

@[simp] theorem problems_ok (a : α) (asked : List Var) :
    ({ outcome := .ok a, asked } : Result α).problems = [] := rfl

@[simp] theorem problems_error (ps : List Problem) (asked : List Var) :
    ({ outcome := .error ps, asked } : Result α).problems = ps := rfl

@[simp] theorem run_pure (vars : Vars) (a : α) :
    (Reader.pure a).run vars = { outcome := .ok a, asked := [] } := by rw [run_eq]; rfl

@[simp] theorem run_ask (vars : Vars) (v : Var) (k : Option String → Reader α) :
    (Reader.ask v k).run vars =
      let r := (k (vars.get v.name)).run vars
      { r with asked := v :: r.asked } := by simp only [run_eq, raw_ask]; rfl

@[simp] theorem run_problem (vars : Vars) (p : Problem) (next : Reader α) :
    (Reader.problem p next).run vars =
      let r := next.run vars
      { outcome := .error (p :: r.problems), asked := r.asked } := by
  simp only [run_eq, raw_problem, seal_problems]
  rfl

/-- A run has no problem exactly when it gives a value: there is no value beside a problem, and
no failure without one. -/
theorem problems_eq_nil_iff (vars : Vars) (r : Reader α) :
    (r.run vars).problems = [] ↔ ∃ a, (r.run vars).outcome = .ok a := by
  rw [run_eq]
  unfold Raw.seal Result.problems
  cases h : (raw vars r).problems <;> simp

/-- Problems accumulate: a reader that goes on from `r` gives `r`'s problems and then its own,
whatever `r` found, so `read` lists every problem, not the first. It goes on from the value `r`
read, or from a stand-in where `r` read none; with no problem it gives what going on from `r`'s
value gives. -/
theorem run_bind (vars : Vars) (r : Reader α) (f : α → Reader β) :
    ∃ a, (∀ a', (r.run vars).outcome = .ok a' → a = a')
      ∧ ((r.bind f).run vars).problems = (r.run vars).problems ++ ((f a).run vars).problems
      ∧ ((r.bind f).run vars).asked = (r.run vars).asked ++ ((f a).run vars).asked
      ∧ ((r.run vars).problems = [] → ((r.bind f).run vars).outcome = ((f a).run vars).outcome) := by
  refine ⟨(raw vars r).value, ?_, ?_, ?_, ?_⟩
  · intro a' h
    rw [run_eq] at h
    unfold Raw.seal at h
    split at h <;> simp_all
  · simp only [run_eq, seal_problems, raw_bind]
  · simp only [run_eq, raw_bind]; rfl
  · intro h
    rw [run_eq, seal_problems] at h
    simp only [run_eq, raw_bind, Raw.seal, h, List.nil_append]

/-- A reader reads only the variables it asks for: two environments that agree on those give
the same run. So the configurations an application can have are the values of `describe`'s
variables, and nothing else in the environment changes them. -/
theorem run_congr (r : Reader α) (vars vars' : Vars)
    (h : ∀ v ∈ (r.run vars).asked, vars.get v.name = vars'.get v.name) :
    r.run vars = r.run vars' := by
  induction r with
  | pure a => rfl
  | ask v k ih =>
    simp only [run_ask, List.mem_cons] at h ⊢
    have hv := h v (.inl rfl)
    rw [← hv, ih _ fun w hw => h w (.inr hw)]
  | problem p next ih =>
    simp only [run_problem] at h ⊢
    rw [ih h]

end Reader

/-- A secret's value never reaches a problem: reading one finds it unset or not at all. -/
theorem secret_problems (vars : Vars) (name doc : String) :
    ∀ p ∈ ((secret name doc).run vars).problems, p = { name, why := .unset } := by
  intro p hp
  simp only [secret, Reader.run_ask] at hp
  split at hp <;> simp_all

/-- A refused or unset required secret never leaks its value or parser error: every problem is
`hidden` or `unset`. -/
theorem field_secret_problems {α : Type} (vars : Vars) (v : Var) (parse : String → Except String α)
    (hs : v.secret = true) :
    ∀ p ∈ ((field v parse).run vars).problems,
      p = { name := v.name, why := .hidden } ∨ p = { name := v.name, why := .unset } := by
  intro p hp
  simp only [field, Reader.run_ask] at hp
  split at hp
  · split at hp <;> simp_all
  · split at hp <;> simp_all

/-- Secret bytes never reach a problem: a value too short is only said to be short. -/
theorem secretBytes?_problems (vars : Vars) (name doc : String) :
    ∀ p ∈ ((secretBytes? name doc).run vars).problems,
      p = { name, why := .short Hmac.Key.bytes_min } := by
  intro p hp
  simp only [secretBytes?, Reader.run_ask] at hp
  split at hp
  · simp at hp
  · split at hp <;> simp_all

/-- Required secret bytes never reach a problem: they are unset, or only said to be short. -/
theorem secretBytes_problems (vars : Vars) (name doc : String) :
    ∀ p ∈ ((secretBytes name doc).run vars).problems,
      p = { name, why := .short Hmac.Key.bytes_min } ∨ p = { name, why := .unset } := by
  intro p hp
  simp only [secretBytes, Reader.run_ask] at hp
  split at hp
  · simp_all
  · split at hp <;> simp_all

/-- A key's value never reaches a problem: one too short is only said to be short. -/
theorem key?_problems (vars : Vars) (name doc : String) :
    ∀ p ∈ ((key? name doc).run vars).problems, p = { name, why := .short Hmac.Key.bytes_min } := by
  intro p hp
  obtain ⟨_, _, h, _⟩ := Reader.run_bind vars (secretBytes? name doc)
    (fun bytes => .pure (bytes.map Hmac.Key.ofBytes))
  rw [key?, h] at hp
  exact secretBytes?_problems vars name doc p (by simpa using hp)

/-- A required key's value never reaches a problem: it is unset, or only said to be short. -/
theorem key_problems (vars : Vars) (name doc : String) :
    ∀ p ∈ ((key name doc).run vars).problems,
      p = { name, why := .short Hmac.Key.bytes_min } ∨ p = { name, why := .unset } := by
  intro p hp
  obtain ⟨_, _, h, _⟩ := Reader.run_bind vars (secretBytes name doc)
    (fun bytes => .pure (Hmac.Key.ofBytes bytes))
  rw [key, h] at hp
  exact secretBytes_problems vars name doc p (by simpa using hp)

end Lanes.Environment
