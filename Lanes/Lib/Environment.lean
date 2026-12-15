/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Secret
public import Lanes.Data.Time

/-!
# The environment

Use it for an application's settings: one `Reader` (`setup` in `<App>/Config.lean`) that reads
every variable once at start, through `Environment.get`, `Environment.need`, `Environment.opt`,
`Environment.secret`, `Environment.key` and their rules (`Rule.atLeast`, `Rule.atMost`,
`Rule.within`, `Environment.distinct`, `Environment.pairOrNeither`), beside the variables every
Lanes binary reads (`App.envReader`). `main` runs it with `Environment.load`, which reads `.env`
too and prints every problem at once, and `--env-example` prints `.env.example` from it.
Instead of: `IO.getEnv` where a value is needed, a parse or bounds check by hand, a secret in a
log or an error message, or an `.env.example` written by hand.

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

What a value must be beyond its type is said, not hand-checked: a `Rule` on `get`, `need`, `opt`
or `field` (`Rule.atLeast`, `Rule.within`) refuses a value or a default that breaks it
(`get_rules`, `need_rules`); `Value.refine` makes a type of an `ofString?`; `distinct` refuses
two secrets of the same bytes, compared in constant time, without showing them
(`distinct_problems`, `clashes_eq_nil`); `pairOrNeither` reads two variables set together or not
at all (`pairOrNeither_ok`). Each rule is listed by `describe` with its variable (`Reader.says`),
so `.env.example` says it.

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
  /-- What a value must be beyond its type, as `.env.example` says it: "at least 1", "differs
  from KEY". -/
  rules : List String := []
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
  /-- A rule `name`'s value must keep, said for `describe`: a check across variables
  (`distinct`, `pairOrNeither`) says it of each variable it reads. -/
  | says (name rule : String) (next : Reader α)

namespace Reader

variable {α β : Type}

def bind : Reader α → (α → Reader β) → Reader β
  | .pure a, f => f a
  | .ask v k, f => .ask v fun s => (k s).bind f
  | .problem p next, f => .problem p (next.bind f)
  | .says name rule next, f => .says name rule (next.bind f)

instance : Monad Reader where
  pure := .pure
  bind := bind

/-- A run as it is made: every problem in the order found, every variable asked, and a value
that is a stand-in where there is a problem. It does not leave this module. -/
private structure Raw (α : Type) where
  value : α
  problems : List Problem
  asked : List Var
  said : List (String × String)

private def rawIn {m : Type → Type} [Monad m] (get : String → m (Option String)) :
    Reader α → m (Raw α)
  | .pure a => return { value := a, problems := [], asked := [], said := [] }
  | .ask v k => do
    let r ← rawIn get (k (← get v.name))
    return { r with asked := v :: r.asked }
  | .problem p next => do
    let r ← rawIn get next
    return { r with problems := p :: r.problems }
  | .says name rule next => do
    let r ← rawIn get next
    return { r with said := (name, rule) :: r.said }

/-- What a run gave: the value, or every problem in the order found, and every variable asked.
There is no value beside a problem, so a stand-in the reader went on with is never given out. -/
structure Result (α : Type) where
  outcome : Except (List Problem) α
  asked : List Var
  /-- The rules said of variables (`Reader.says`), each with its variable's name. -/
  said : List (String × String) := []

/-- The problems of a run: none when it gave a value. -/
def Result.problems (res : Result α) : List Problem :=
  match res.outcome with
  | .ok _ => []
  | .error ps => ps

private def Raw.seal (raw : Raw α) : Result α :=
  { outcome := if raw.problems.isEmpty then .ok raw.value else .error raw.problems
    asked := raw.asked
    said := raw.said }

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

/-- The variables `r` asks for when none is set: what a deploy may set, each with the rules said
of it. -/
def describe {α : Type} (r : Reader α) : List Var :=
  let res := r.run []
  res.asked.map fun v => { v with rules := v.rules ++ (res.said.filter (·.1 == v.name)).map (·.2) }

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

/-- A unit-tagged duration (`"500ms"`, `"30s"`, `"5m"`, `"2h"`, `"1d"`). -/
instance : Value Duration where
  parse s := match Duration.parse? s with
    | some d => .ok d
    | none => .error "not a duration (expected e.g. 500ms, 30s, 5m, 2h, 1d)"
  text d := toString d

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

/-- A type read by a function that refuses what is not one, such as an `ofString?`: `why` says what
a value must be (`Value.refine Http.Slug.ofString? (·.text) "a path segment"`). -/
@[instance_reducible] def Value.refine {α : Type} (parse : String → Option α) (text : α → String)
    (why : String) : Value α where
  parse s := match parse s with
    | some a => .ok a
    | none => .error s!"not {why}"
  text := text

/-- A rule a value must keep beyond its type: what it says, and whether a value keeps it. -/
structure Rule (α : Type) where
  says : String
  holds : α → Bool

/-- At least `n`. -/
def Rule.atLeast (n : Nat) : Rule Nat := ⟨s!"at least {n}", (n ≤ ·)⟩

/-- At most `n`. -/
def Rule.atMost (n : Nat) : Rule Nat := ⟨s!"at most {n}", (· ≤ n)⟩

/-- From `lo` to `hi`. -/
def Rule.within (lo hi : Nat) : Rule Nat := ⟨s!"from {lo} to {hi}", fun n => lo ≤ n && n ≤ hi⟩

/-- `parse` then each of `rules`: the first a value breaks refuses it. -/
def Rule.parseWith {α : Type} (parse : String → Except String α) (rules : List (Rule α))
    (s : String) : Except String α :=
  match parse s with
  | .error why => .error why
  | .ok a => match rules.find? (!·.holds a) with
    | some r => .error s!"not {r.says}"
    | none => .ok a

open Reader

/-- Record a problem and go on. -/
private def complain (name : String) (why : Why) : Reader Unit :=
  .problem { name, why } (.pure ())

/-- The variable `v` parsed by `parse` and kept to `rules`, falling back to `v.default` when unset,
or `none` when neither is present (emitting `.unset` when `v.required`) or the value is refused (a
problem), a default as much as a value. A secret's refused value is a `hidden` problem. -/
def field {α : Type} (v : Var) (parse : String → Except String α) (rules : List (Rule α) := []) :
    Reader (Option α) :=
  .ask { v with rules := v.rules ++ rules.map (·.says) } fun val =>
    match val.orElse fun _ => v.default with
    | none => if v.required then .problem { name := v.name, why := .unset } (.pure none) else .pure none
    | some s => match Rule.parseWith parse rules s with
      | .ok a => .pure (some a)
      | .error why => .problem { name := v.name, why := if v.secret then .hidden else .invalid s why }
          (.pure none)

/-- The variable `name` if it is set, kept to `rules`. -/
def opt {α : Type} [Value α] (name : String) (doc : String := "") (rules : List (Rule α) := []) :
    Reader (Option α) :=
  field { name, doc } Value.parse rules

/-- The variable `name`, or `default` when it is unset, kept to `rules` (`get_rules`). A default
that breaks a rule is a problem at every start. -/
def get {α : Type} [Value α] (name : String) (default : α) (doc : String := "")
    (rules : List (Rule α) := []) : Reader α :=
  return (← field { name, doc, default := some (Value.text default) } Value.parse rules).getD default

/-- The variable `name`, which must be set, kept to `rules`. -/
def need {α : Type} [Value α] [Inhabited α] (name : String) (doc : String := "")
    (rules : List (Rule α) := []) : Reader α :=
  return (← field { name, doc, required := true } Value.parse rules).getD default

/-- The secret `name` if it is set. -/
def secret? (name : String) (doc : String := "") : Reader (Option Secret) :=
  field { name, doc, secret := true } fun s => .ok ⟨s⟩

/-- The secret `name`, which must be set. -/
def secret (name : String) (doc : String := "") : Reader Secret :=
  .ask { name, doc, required := true, secret := true } fun
    | none => .problem { name, why := .unset } (.pure default)
    | some s => .pure ⟨s⟩

/-- A stand-in for the secret bytes `name` when they could not be read, which no run gives out: its
name's bytes and then 32 zero bytes, so that two stand-ins are never the same bytes and
`distinct` finds no clash between two secrets neither of which was read. -/
private def noBytes (name : String) : Secret.Bytes :=
  ⟨name.toUTF8 ++ ⟨Array.replicate 32 0⟩, by
    simp only [ByteArray.size_append]
    exact Nat.le_add_left _ _⟩

/-- The secret bytes `name` if it is set: the UTF-8 bytes of the variable's text, which must be at
least 32 bytes, as 32 characters of ASCII are. A text is as strong as it is random, so give 32
random bytes in an encoding that is text, such as the 64 characters of `openssl rand -hex 32`.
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
    | none => .problem { name, why := .unset } (.pure (noBytes name))
    | some s =>
      if long : Hmac.Key.bytes_min ≤ s.toUTF8.size then .pure ⟨s.toUTF8, long⟩
      else .problem { name, why := .short Hmac.Key.bytes_min } (.pure (noBytes name))

/-- The signing key `name` if it is set, read as `secretBytes?` reads it: at least 32 bytes of
text. -/
def key? (name : String) (doc : String := "") : Reader (Option Hmac.Key) :=
  (secretBytes? name doc).bind fun bytes => .pure (bytes.map Hmac.Key.ofBytes)

/-- The signing key `name`, which must be set, read as `secretBytes?` reads it. -/
def key (name : String) (doc : String := "") : Reader Hmac.Key :=
  (secretBytes name doc).bind fun bytes => .pure (Hmac.Key.ofBytes bytes)

/-- Whether two secrets are set to the same bytes, compared in constant time
(`Bytes.sameReference`); unset is the same as nothing. -/
def sameSecret : Option ByteArray → Option ByteArray → Bool
  | some a, some b => Bytes.sameReference a b
  | _, _ => false

/-- Each secret of `secrets` set to the same bytes as one before it, with the first such one's
name: names only. -/
def clashes (secrets : List (String × Option ByteArray)) : List (String × String) :=
  secrets.zipIdx.filterMap fun ((name, b), i) =>
    if b.isSome then ((secrets.take i).find? (sameSecret ·.2 b)).map (name, ·.1) else none

/-- A problem for each of `clashes` and then `next`. -/
def problemsOf {α : Type} (clashed : List (String × String)) (next : Reader α) : Reader α :=
  clashed.foldr (fun (name, first) next =>
    .problem { name, why := .refused s!"the same as {first}: they must differ" } next) next

/-- Each of `secrets` set to the same bytes as one before it is a problem with its name, which
says which it repeats and never the bytes (`distinct_problems`); so a run of it with no problem
has every two set differ (`clashes_eq_nil`). Each says it differs from the others, for
`describe`. Use it instead of comparing secrets by hand, where a message could show one. -/
def distinct (secrets : List (String × Option ByteArray)) : Reader Unit :=
  let names := (secrets.map (·.1)).eraseDups
  names.foldr (fun name next =>
    match names.filter (· != name) with
    | [] => next
    | others => .says name s!"differs from {", ".intercalate others}" next)
    (problemsOf (clashes secrets) (.pure ()))

/-- The two variables read as `a` and `b`: both when both are set, none when neither is, and a
problem with the one unset when only one is (`pairOrNeither_ok`), naming no value. Each says it
is set with the other, for `describe`. Use it instead of checking by hand that two variables are set
together. -/
def pairOrNeither {α β : Type} (a : String × Option α) (b : String × Option β) :
    Reader (Option (α × β)) :=
  .says a.1 s!"set with {b.1}, or neither" <| .says b.1 s!"set with {a.1}, or neither" <|
    match a.2, b.2 with
    | some x, some y => .pure (some (x, y))
    | none, none => .pure none
    | some _, none => .problem { name := b.1, why := .refused s!"set with {a.1}, or neither" } (.pure none)
    | none, some _ => .problem { name := a.1, why := .refused s!"set with {b.1}, or neither" } (.pure none)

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

private theorem raw_says (vars : Vars) (name rule : String) (next : Reader α) :
    raw vars (.says name rule next) =
      { raw vars next with said := (name, rule) :: (raw vars next).said } := rfl

private theorem raw_bind (vars : Vars) (r : Reader α) (f : α → Reader β) :
    raw vars (r.bind f) =
      let a := raw vars r
      let b := raw vars (f a.value)
      { value := b.value, problems := a.problems ++ b.problems, asked := a.asked ++ b.asked
        said := a.said ++ b.said } := by
  induction r with
  | pure a => rfl
  | ask v k ih => simp [bind, raw_ask, ih]
  | problem p next ih => simp [bind, raw_problem, ih]
  | says name rule next ih => simp [bind, raw_says, ih]

@[simp] theorem problems_ok (a : α) (asked : List Var) :
    ({ outcome := .ok a, asked } : Result α).problems = [] := rfl

@[simp] theorem problems_error (ps : List Problem) (asked : List Var) :
    ({ outcome := .error ps, asked } : Result α).problems = ps := rfl

@[simp] theorem run_pure (vars : Vars) (a : α) :
    (Reader.pure a).run vars = { outcome := .ok a, asked := [], said := [] } := by rw [run_eq]; rfl

@[simp] theorem run_ask (vars : Vars) (v : Var) (k : Option String → Reader α) :
    (Reader.ask v k).run vars =
      let r := (k (vars.get v.name)).run vars
      { r with asked := v :: r.asked } := by simp only [run_eq, raw_ask]; rfl

@[simp] theorem run_problem (vars : Vars) (p : Problem) (next : Reader α) :
    (Reader.problem p next).run vars =
      let r := next.run vars
      { outcome := .error (p :: r.problems), asked := r.asked, said := r.said } := by
  simp only [run_eq, raw_problem, seal_problems]
  rfl

@[simp] theorem run_says (vars : Vars) (name rule : String) (next : Reader α) :
    (Reader.says name rule next).run vars =
      let r := next.run vars
      { r with said := (name, rule) :: r.said } := by simp only [run_eq, raw_says]; rfl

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
  | says name rule next ih =>
    simp only [run_says] at h ⊢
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

/-! ### Rules and checks across variables -/

/-- A value `Rule.parseWith` gives keeps every rule. -/
theorem Rule.parseWith_holds {α : Type} (parse : String → Except String α) (rules : List (Rule α))
    (s : String) (a : α) (h : Rule.parseWith parse rules s = .ok a) : ∀ r ∈ rules, r.holds a = true := by
  intro r hr
  unfold Rule.parseWith at h
  split at h
  · cases h
  · rename_i a' ha
    split at h
    · cases h
    · rename_i hnone
      cases h
      have := List.find?_eq_none.mp hnone r hr
      simpa using this

/-- A value `field` reads keeps its rules. -/
theorem field_rules {α : Type} (vars : Vars) (v : Var) (parse : String → Except String α)
    (rules : List (Rule α)) (a : α) (h : ((field v parse rules).run vars).outcome = .ok (some a)) :
    ∀ r ∈ rules, r.holds a = true := by
  simp only [field, Reader.run_ask] at h
  split at h
  · split at h <;> simp at h
  · rename_i s _
    split at h
    · rename_i a' ha
      simp only [Reader.run_pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact Rule.parseWith_holds parse rules s a' ha
    · simp at h

/-- `field` with a default, or required, gives a value or a problem, never none. -/
private theorem field_some {α : Type} (vars : Vars) (v : Var) (parse : String → Except String α)
    (rules : List (Rule α)) (hv : v.default.isSome ∨ v.required = true) :
    ((field v parse rules).run vars).outcome ≠ .ok none := by
  simp only [field, Reader.run_ask]
  split
  · rename_i h
    split
    · simp
    · rename_i hr
      rcases hv with hd | hr'
      · obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
        rw [hd'] at h
        cases hg : vars.get v.name <;> simp [hg, Option.orElse] at h
      · simp_all
  · split <;> simp

/-- A value read by `field` with a default or required, then that value or `d`, keeps its rules. -/
private theorem getD_rules {α : Type} (vars : Vars) (v : Var) (parse : String → Except String α)
    (rules : List (Rule α)) (d : α) (hv : v.default.isSome ∨ v.required = true) (a : α)
    (h : (((field v parse rules).bind fun o => .pure (o.getD d)).run vars).outcome = .ok a) :
    ∀ r ∈ rules, r.holds a = true := by
  let fr := field v parse rules
  obtain ⟨x, hx, hp, -, ho⟩ := Reader.run_bind vars fr (fun o => .pure (o.getD d))
  have hnil : (fr.run vars).problems = [] := by
    have : ((fr.bind fun o => .pure (o.getD d)).run vars).problems = [] :=
      (Reader.problems_eq_nil_iff _ _).mpr ⟨a, h⟩
    rw [hp] at this
    exact List.append_eq_nil_iff.mp this |>.1
  obtain ⟨y, hy⟩ := (Reader.problems_eq_nil_iff _ _).mp hnil
  have hxy := hx y hy
  subst hxy
  rw [ho hnil] at h
  simp only [Reader.run_pure, Except.ok.injEq] at h
  cases x with
  | none => exact absurd hy (field_some vars v parse rules hv)
  | some y => simp at h; subst h; exact field_rules vars v parse rules y hy

/-- A value `get` reads, from the environment or its default, keeps its rules. -/
theorem get_rules {α : Type} [Value α] (vars : Vars) (name : String) (default : α) (doc : String)
    (rules : List (Rule α)) (a : α) (h : ((get name default doc rules).run vars).outcome = .ok a) :
    ∀ r ∈ rules, r.holds a = true :=
  getD_rules vars _ Value.parse rules default (.inl rfl) a h

/-- A value `need` reads keeps its rules. -/
theorem need_rules {α : Type} [Value α] [Inhabited α] (vars : Vars) (name : String) (doc : String)
    (rules : List (Rule α)) (a : α) (h : ((need name doc rules).run vars).outcome = .ok a) :
    ∀ r ∈ rules, r.holds a = true :=
  getD_rules vars _ Value.parse rules default (.inr rfl) a h

private theorem problemsOf_run {α : Type} (vars : Vars) (clashed : List (String × String))
    (next : Reader α) :
    ((problemsOf clashed next).run vars).problems = clashed.map (fun (name, first) =>
      { name, why := .refused s!"the same as {first}: they must differ" }) ++ (next.run vars).problems := by
  induction clashed with
  | nil => rfl
  | cons c cs ih =>
    simp only [problemsOf, List.foldr_cons, Reader.run_problem, List.map_cons, List.cons_append] at ih ⊢
    unfold Result.problems at ih ⊢
    simp only [List.cons.injEq, true_and]
    exact ih

private theorem fold_problems {α : Type} (vars : Vars) (names : List String)
    (step : String → Reader α → Reader α)
    (h : ∀ name next, ((step name next).run vars).problems = (next.run vars).problems)
    (next : Reader α) :
    ((names.foldr step next).run vars).problems = (next.run vars).problems := by
  induction names with
  | nil => rfl
  | cons n ns ih => simp only [List.foldr_cons]; rw [h]; exact ih

/-- `distinct`'s problems are its `clashes`, each named by the secret that repeats another, and
saying which: no bytes. -/
theorem distinct_problems (vars : Vars) (secrets : List (String × Option ByteArray)) :
    ((distinct secrets).run vars).problems = (clashes secrets).map (fun (name, first) =>
      { name, why := .refused s!"the same as {first}: they must differ" }) := by
  unfold distinct
  simp only
  rw [fold_problems vars _ _ (fun name next => by split <;> simp only [Reader.run_says] <;> rfl),
    problemsOf_run]
  simp

/-- With no `clashes`, every two secrets set differ: a run of `distinct` with no problem
(`distinct_problems`) has read no two the same. -/
theorem clashes_eq_nil (secrets : List (String × Option ByteArray)) (h : clashes secrets = [])
    (i j : Nat) (hij : i < j) (hj : j < secrets.length) (hset : secrets[j].2.isSome = true) :
    secrets[i].2 ≠ secrets[j].2 := by
  unfold clashes at h
  have hmem : (secrets[j], j) ∈ secrets.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hj])
  have hnone := List.filterMap_eq_nil_iff.mp h _ hmem
  simp only [hset, ite_true, Option.map_eq_none_iff, List.find?_eq_none] at hnone
  have hi : secrets[i] ∈ secrets.take j :=
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  intro heq
  have := hnone _ hi
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hset
  rw [heq, hx] at this
  exact this ((Bytes.sameReference_iff x x).mpr rfl)

/-- `pairOrNeither` gives no problem exactly when both or neither are set, and then both when
both are. -/
theorem pairOrNeither_ok {α β : Type} (vars : Vars) (a : String × Option α) (b : String × Option β) :
    (((pairOrNeither a b).run vars).problems = [] ↔ a.2.isSome = b.2.isSome)
      ∧ ∀ x y, ((pairOrNeither a b).run vars).outcome = .ok (some (x, y)) →
        a.2 = some x ∧ b.2 = some y := by
  obtain ⟨na, oa⟩ := a
  obtain ⟨nb, ob⟩ := b
  cases oa <;> cases ob <;> simp [pairOrNeither, Reader.run_says, Result.problems]

end Lanes.Environment
