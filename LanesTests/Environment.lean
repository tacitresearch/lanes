/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Model
import Lanes.Check

/-!
The reader of the environment (`Lanes/Lib/Environment.lean`): every problem at once, no
secret shown, defaults listed, and an application model-checked under each of several
configurations. Live, `Environment.load` reads the process's environment.
-/

namespace LanesTests.Environment

open Lanes Lanes.Environment

inductive Mode where
  | dev | prod
  deriving DecidableEq, Repr, Inhabited

instance : Value Mode := .oneOf [("dev", .dev), ("prod", .prod)]

structure Config where
  host : String
  port : UInt16
  password : Secret
  limit : Nat
  mode : Mode
  deriving Repr

def key32 : String := String.ofList (List.replicate 32 'k')

def config : Reader Config := do
  let host ← get "APP_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let port ← need "APP_PORT"
  let password ← secret "APP_DB_PASSWORD"
  let limit ← get "APP_LIMIT" 3
  check (0 < limit && limit ≤ 10) "APP_LIMIT" "must be from 1 to 10"
  let mode ← get "APP_MODE" Mode.dev
  return { host, port, password, limit, mode }

def names (ps : List Problem) : List String := ps.map (·.name)

def problems (vars : Vars) : List Problem :=
  match read config vars with
  | .ok _ => []
  | .error ps => ps

def valid : Vars := [("APP_PORT", "8080"), ("APP_DB_PASSWORD", "hunter2hunter2")]

/-- A counter that stops at the limit its configuration gives. -/
def counterStep (cfg : Config) (n : Nat) : Nat :=
  if n < cfg.limit then n + 1 else n

/-- The counter under the configuration `vars` gives, model-checked: it never passes its limit
and reaches it. -/
def checkUnder (vars : Vars) : Bool :=
  match read config vars with
  | .error _ => false
  | .ok cfg =>
    let script : Check.Machine (Nat × Nat) Unit :=
      { init := [(0, 12)]
        next := fun (n, left) => if left > 0 then [((), (counterStep cfg n, left - 1))] else [] }
    (Check.search script
      [ .always "the count stays within the limit" fun w => w.1 ≤ cfg.limit,
        .sometimes "the count reaches the limit" fun w => w.1 == cfg.limit ]).ok

def tests : List (String × Bool) :=
  let bad : Vars := [("APP_PORT", "http"), ("APP_DB_PASSWORD", ""), ("APP_LIMIT", "0"),
    ("APP_MODE", "staging")]
  let refused := (field (α := Nat) { name := "TOKEN", secret := true }
    (fun s => .error s!"{s} is not a number")).run [("TOKEN", "tok-123")]
  [ ("environment: a valid environment is read, with the defaults for what is unset",
      match read config valid with
      | .ok c => c.host == "127.0.0.1" && c.port == 8080 && c.password.reveal == "hunter2hunter2"
          && c.limit == 3 && c.mode == .dev
      | .error _ => false),
    ("environment: with nothing set, both required variables are named at once",
      names (problems []) == ["APP_PORT", "APP_DB_PASSWORD"]),
    ("environment: every bad value is named at once, an empty one as unset",
      names (problems bad) == ["APP_PORT", "APP_DB_PASSWORD", "APP_LIMIT", "APP_MODE"]
        && (problems bad)[1]? == some { name := "APP_DB_PASSWORD", why := .unset }),
    ("environment: a problem shows a plain value and why it was refused",
      ((problems bad).map Problem.render).head? == some "APP_PORT=\"http\": not a port"),
    ("environment: a refused secret shows neither its value nor what was said of it",
      refused.problems == [{ name := "TOKEN", why := .hidden }]
        && !((refused.problems.map Problem.render).any (·.contains "tok-123"))),
    ("environment: a configuration holding a secret prints without it",
      match read config valid with
      | .ok c => !(toString (repr c)).contains "hunter2" && (toString (repr c)).contains "<secret>"
      | .error _ => false),
    ("environment: describe lists every variable with its default",
      (describe config).map (fun v => (v.name, v.default, v.required, v.secret)) ==
        [("APP_HOST", some "127.0.0.1", false, false), ("APP_PORT", none, true, false),
         ("APP_DB_PASSWORD", none, true, true), ("APP_LIMIT", some "3", false, false),
         ("APP_MODE", some "dev", false, false)]),
    ("environment: values of each kind are parsed",
      (read (get "L" ([] : List Nat)) [("L", "1, 2,,3")]).toOption == some [1, 2, 3]
        && (read (get "B" false) [("B", "YES")]).toOption == some true
        && read (get "P" (0 : UInt16)) [("P", "65536")] matches .error _),
    ("environment: an application is model-checked under each of several configurations",
      [1, 2, 5].all fun n => checkUnder (("APP_LIMIT", toString n) :: valid)),
    ("environment: field honors Var.default when the variable is unset",
      (read (field (α := Nat) { name := "APP_RETRIES", default := some "5" } Value.parse) []).toOption
          == some (some 5)
        && (read (field (α := Nat) { name := "APP_RETRIES", default := some "5" } Value.parse)
            [("APP_RETRIES", "9")]).toOption == some (some 9)),
    ("environment: field honors Var.required when the variable is unset or empty",
      (match read (field (α := Nat) { name := "APP_REQ", required := true } Value.parse) [] with
        | .error ps => ps == [{ name := "APP_REQ", why := .unset }]
        | .ok _ => false)
        && (match read (field (α := Nat) { name := "APP_REQ", required := true } Value.parse) [("APP_REQ", "")] with
          | .error ps => ps == [{ name := "APP_REQ", why := .unset }]
          | .ok _ => false)
        && (read (field (α := Nat) { name := "APP_REQ", required := true } Value.parse) [("APP_REQ", "7")]).toOption
          == some (some 7)),
    ("environment: a key of 31 bytes is refused and one of 32 is its UTF-8 bytes, é counting two",
      (Hmac.Key.of? (String.ofList (List.replicate 31 'k')).toUTF8).isNone
        && ((Hmac.Key.of? key32.toUTF8).map (·.bytes)) == some key32.toUTF8
        && (Hmac.Key.of? (String.ofList (List.replicate 16 'é')).toUTF8).isSome
        && (Hmac.Key.of? (String.ofList (List.replicate 15 'é') ++ "k").toUTF8).isNone
        && ((read (key "APP_KEY") [("APP_KEY", key32)]).toOption.map (·.bytes)) == some key32.toUTF8
        && ((read (key? "APP_KEY") [("APP_KEY", key32)]).toOption.map (·.map (·.bytes)))
          == some (some key32.toUTF8)
        && ((read (key? "APP_KEY") []).toOption.map (·.isNone)) == some true),
    ("environment: a key too short or unset is a problem that does not show it",
      (match read (key "APP_KEY") [("APP_KEY", "hunter2")] with
        | .error ps => ps == [{ name := "APP_KEY", why := .short 32 }]
            && ps.map (·.render) == ["APP_KEY: shorter than 32 bytes (a secret, not shown)"]
        | .ok _ => false)
        && (match read (key? "APP_KEY") [("APP_KEY", String.ofList (List.replicate 31 'k'))] with
          | .error ps => ps == [{ name := "APP_KEY", why := .short 32 }]
          | .ok _ => false)
        && (match read (secretBytes "APP_PEPPER") [("APP_PEPPER", "hunter2")] with
          | .error ps => ps == [{ name := "APP_PEPPER", why := .short 32 }]
          | .ok _ => false)
        && ((read (secretBytes? "APP_PEPPER") [("APP_PEPPER", key32)]).toOption.map (·.map (·.val)))
          == some (some key32.toUTF8)
        && (match read (key "APP_KEY") [] with
          | .error ps => ps == [{ name := "APP_KEY", why := .unset }]
          | .ok _ => false)
        && (describe (key "APP_KEY")).all (fun v => v.secret && v.required)
        && (describe (key? "APP_KEY")).all (fun v => v.secret && !v.required)),
    ("environment: a run with a problem holds no value, so a key unset or too short is no key at all",
      (((key "APP_KEY").run []).outcome matches .error _)
        && (((key "APP_KEY").run [("APP_KEY", "hunter2")]).outcome matches .error _)
        && (((secretBytes "APP_KEY").run []).outcome matches .error _)
        && (((do let k ← key "APP_KEY"; let n ← need (α := Nat) "APP_N"; pure (k, n) : Reader _).run
              [("APP_N", "3")]).outcome matches .error [{ name := "APP_KEY", why := .unset }])
        && (((key "APP_KEY").run [("APP_KEY", key32)]).outcome matches .ok _)
        && ((key "APP_KEY").run [("APP_KEY", key32)]).problems == []) ]

/-- A name no environment sets. -/
def unset : String := "LANES_TEST_UNSET_9f3c1a"

def live : IO (List (String × Bool)) := do
  let path ← IO.getEnv "PATH"
  let loaded ← load (opt (α := String) "PATH")
  let failed ← try
      discard <| load (do let _ ← need (α := Nat) unset; secret unset) "test"
      pure ""
    catch e => pure (toString e)
  let read ← vars ["PATH", unset]
  return [
    ("environment: load reads the process's environment", loaded == path),
    ("environment: vars reads the variables named that are set, as they are",
      read == (path.map ("PATH", ·)).toList),
    ("environment: load fails naming every problem, one a line",
      failed == s!"test: the environment is not valid:\n  {unset} is not set\n  {unset} is not set") ]

end LanesTests.Environment
