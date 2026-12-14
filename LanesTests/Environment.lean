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
  let limit ← get "APP_LIMIT" 3 (rules := [.within 1 10])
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

/-- A schema with one table watched by `/_lanes/live` beside one that is not. -/
def liveSchema : Db.Sql.Schema :=
  [{ name := "counts", columns := [{ name := "id", ty := .int }], key := 1 },
   { name := "notes", columns := [{ name := "id", ty := .int }], key := 1, live := true }]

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

/-! ## Rules and checks across variables -/

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

structure Slugish where
  text : String
  deriving BEq

instance : Value Slugish :=
  .refine (fun s => if s.all (fun c => c.isLower || c == '-') && !s.isEmpty then some ⟨s⟩ else none)
    (·.text) "a slug: lowercase letters and -"

def ruleTests : List (String × Bool) :=
  let lock := get "LOCK_S" 300 (rules := [.atLeast 1])
  let mem := need (α := Nat) "MEM" (rules := [.within 8 64])
  let bytes (t : String) : Option ByteArray := some t.toUTF8
  let pair (a b : Option String) := (pairOrNeither ("ID", a) ("SECRET", b)).run []
  [ ("rules: a value at the bound is read and one past it is refused, saying the rule",
      read lock [("LOCK_S", "1")] == .ok 1
        && (match read lock [("LOCK_S", "0")] with
          | .error ps => ps.map (·.render) == ["LOCK_S=\"0\": not at least 1"]
          | .ok _ => false)
        && read (get "MAX" 3 (rules := [.atMost 5])) [("MAX", "5")] == .ok 5
        && (match read (get "MAX" 3 (rules := [.atMost 5])) [("MAX", "6")] with
          | .error ps => ps.map (·.render) == ["MAX=\"6\": not at most 5"]
          | .ok _ => false)
        && read mem [("MEM", "8")] == .ok 8 && read mem [("MEM", "64")] == .ok 64
        && (read mem [("MEM", "7")]).toOption.isNone && (read mem [("MEM", "65")]).toOption.isNone),
    ("rules: a default that breaks a rule is a problem at every start",
      (read (get "N" 0 (rules := [.atLeast 1])) []).toOption.isNone),
    ("rules: a secret that breaks a rule is refused without its value",
      match read (field { name := "K", secret := true } (fun s => .ok s.length)
          [⟨"at least 40", (40 ≤ ·)⟩]) [("K", "hunter2")] with
      | .error ps => ps == [{ name := "K", why := .hidden }]
      | .ok _ => false),
    ("rules: a refined type refuses what its parser refuses, saying what it must be",
      read (opt (α := Slugish) "SLUG") [("SLUG", "a-b")] == .ok (some ⟨"a-b"⟩)
        && (match read (opt (α := Slugish) "SLUG") [("SLUG", "A b")] with
          | .error ps => ps.map (·.render) == ["SLUG=\"A b\": not a slug: lowercase letters and -"]
          | .ok _ => false)),
    ("distinct: two secrets of the same bytes are a problem naming both and showing neither",
      match ((distinct [("A", bytes "hunter2"), ("B", bytes "hunter2")]).run []).problems with
      | [p] => p.name == "B" && p.render == "B: the same as A: they must differ" && !p.render.contains "hunter2"
      | _ => false),
    ("distinct: secrets that differ, or are unset, are no problem; a third repeating the first is",
      ((distinct [("A", bytes "x"), ("B", bytes "y"), ("C", none), ("D", none)]).run []).problems == []
        && (((distinct [("A", bytes "x"), ("B", bytes "y"), ("C", bytes "x")]).run []).problems.map (·.name))
          == ["C"]),
    ("distinct: a name given once, or twice, says no empty rule and each other name once",
      (describe (distinct [("A", none)])).isEmpty
        && (((distinct [("A", none), ("A", none), ("B", none)]).run []).said
          == [("A", "differs from B"), ("B", "differs from A")])),
    ("distinct: two required keys unset, or too short, are those problems alone, not a clash",
      let two : Reader Unit := do
        let a ← key "A_KEY"
        let b ← key "B_KEY"
        distinct [("A_KEY", some a.bytes), ("B_KEY", some b.bytes)]
      ((two.run []).problems.map (·.name)) == ["A_KEY", "B_KEY"]
        && ((two.run [("A_KEY", "short"), ("B_KEY", "short")]).problems
          == [{ name := "A_KEY", why := .short 32 }, { name := "B_KEY", why := .short 32 }])),
    ("pairOrNeither: both is the pair, neither is none, and one alone is a problem with the other",
      (pair (some "i") (some "s")).outcome == .ok (some ("i", "s"))
        && (pair none none).outcome == .ok none
        && (pair (some "i") none).problems == [{ name := "SECRET", why := .refused "set with ID, or neither" }]
        && (pair none (some "s")).problems == [{ name := "ID", why := .refused "set with SECRET, or neither" }]),
    ("describe: each variable carries the rules said of it, and the example prints them",
      let r : Reader Unit := do
        let k ← key? "APP_KEY"
        let p ← secretBytes? "APP_PEPPER"
        let _ ← get "APP_N" 3 (rules := [.atLeast 1])
        distinct [("APP_KEY", k.map (·.bytes)), ("APP_PEPPER", p.map (·.val))]
      ((describe r).map (fun v => (v.name, v.rules))) ==
          [("APP_KEY", ["differs from APP_PEPPER"]), ("APP_PEPPER", ["differs from APP_KEY"]),
           ("APP_N", ["at least 1"])]
        && (Dotenv.exampleFile "app" (describe r)).contains "# At least 1.\n# APP_N=3"
        && (Dotenv.exampleFile "app" (describe r)).contains "# Differs from APP_PEPPER.\n") ]

/-! ## Dotenv files -/


open Dotenv in
def parsed (text : String) (limits : Limits := {}) : Except Error Vars :=
  parse text.toUTF8 limits

/-- Values that `Dotenv.line` must quote, and some it need not. -/
def awkward : List String :=
  ["", "plain", "127.0.0.1", "https://example.com:8443/a?b=c", "two words", " lead", "trail ",
   "a#b", "# hash", "a #b", "say \"hi\"", "it's", "'single'", "back\\slash", "\\n", "line\nbreak",
   "\n", "tab\there", "$HOME", "${HOME}", "é ü 中", "=", "x=y", "\r", "end\\"]

/-- Values drawn from the characters that matter to the grammar, by a fixed generator. -/
def drawn (count : Nat) : List String :=
  let alphabet := " \t#\"'\\\n=$aZ9_-é".toList
  let rec go : Nat → Nat → List String → List String
    | 0, _, acc => acc
    | n + 1, seed, acc =>
      let len := seed % 9
      let (cs, seed) := (List.range len).foldl (fun (cs, s) _ =>
        let s := (s * 1103515245 + 12345) % 2147483648
        (alphabet[s % alphabet.length]! :: cs, s)) ([], seed)
      go n ((seed * 1103515245 + 12345) % 2147483648) (String.ofList cs :: acc)
  go count 7 []

/-- The file `Dotenv.line` writes of `vars`, one a line. -/
def written (vars : Vars) : String :=
  "\n".intercalate (vars.map fun (n, v) => Dotenv.line n v) ++ "\n"

def bareReader : Reader (String × Option Nat × Secret × Option String) := do
  let host ← get "APP_HOST" "127.0.0.1" (doc := "The address to listen on.")
  let n ← opt (α := Nat) "APP_N" (doc := "A count.\nOn two lines.")
  let key ← secret "APP_KEY" (doc := "The key.")
  let host2 ← opt "APP_HOST" (doc := "Asked again.")
  return (host, n, key, host2)

open Dotenv in
def dotenvTests : List (String × Bool) :=
  let file := "# a comment\n\n  export A=1\nB = two words  # trailing\nC='single # kept \\n'\n" ++
    "D=\"dq \\\"q\\\" \\\\ \\n\" # c\nE=\nF=a#b\nG=$HOME\r\nH= #only a comment\n\tI\t=\t'x'\t\n"
  let ex := exampleFile "app" (describe bareReader)
  let uncomment (line : String) : String :=
    if line.startsWith "# APP_" then (line.drop 2).toString else line
  let filled := "\n".intercalate ((ex.splitOn "\n").map uncomment)
  [ ("dotenv: the grammar's forms are read, each in order",
      parsed file == .ok [("A", "1"), ("B", "two words"), ("C", "single # kept \\n"),
        ("D", "dq \"q\" \\ \n"), ("E", ""), ("F", "a#b"), ("G", "$HOME"), ("H", ""), ("I", "x")]),
    ("dotenv: export before a name is dropped, and export with = after it is a name",
      parsed "export = 1" == .ok [("export", "1")] && parsed "export\tA = 1" == .ok [("A", "1")]),
    ("dotenv: a file with no lines, or only a newline, sets nothing",
      parsed "" == .ok [] && parsed "\n" == .ok [] && parsed "# only\r\n" == .ok []),
    ("dotenv: each malformed line is refused with its number and why",
      parsed "A=1\nnot an assignment\n" == .error (.line 2 .noAssignment)
        && parsed "9A=1" == .error (.line 1 .badName)
        && parsed "A-B=1" == .error (.line 1 .badName)
        && parsed "A=\"open" == .error (.line 1 .unclosedQuote)
        && parsed "A='open" == .error (.line 1 .unclosedQuote)
        && parsed "A=\"\\t\"" == .error (.line 1 .badEscape)
        && parsed "A=\"x\" y" == .error (.line 1 .afterQuote)
        && parsed "A='x'y" == .error (.line 1 .afterQuote)
        && parsed "export A" == .error (.line 1 .noAssignment)
        && parsed "export=1\nexport_A=2" == .ok [("export", "1"), ("export_A", "2")]
        && parsed "A=1\n\nA=2" == .error (.line 3 (.twice "A" 1))),
    ("dotenv: a refused line's message shows the file and line, never its text",
      match parsed "SECRET=\"sk_live_hunter2" with
      | .error e => e.render ".env" == ".env:1: a quote is not closed on its line"
          && !(e.render ".env").contains "hunter2"
      | .ok _ => false),
    ("dotenv: a file of the limit is read and one byte more is refused",
      let limits : Limits := { fileBytes := 8 }
      parsed "A=123456" limits == .ok [("A", "123456")]
        && parsed "A=1234567" limits == .error (.tooLarge 8)),
    ("dotenv: a line of the limit is read and one byte more is refused, with its number",
      let limits : Limits := { lineBytes := 5 }
      parsed "A=123\nB=é4" limits == .ok [("A", "123"), ("B", "é4")]
        && parsed "A=123\nB=1234" limits == .error (.line 2 (.tooLong 5))
        && parsed "A=123\nB=é45" limits == .error (.line 2 (.tooLong 5))),
    ("dotenv: a byte-order mark before line 1 is dropped",
      parse ("\uFEFFA=1\nB=2".toUTF8) == .ok [("A", "1"), ("B", "2")]),
    ("dotenv: load counts each variable read from the file once, and names the file's others",
      report [("A", none), ("B", some "p"), ("A", none), ("C", none), ("D", some "")]
          [("A", "f"), ("B", "f"), ("D", "f"), ("E", "f"), ("F", "")]
        == (1, ["E", "F"])),
    ("dotenv: a file that is not UTF-8 is refused",
      parse (ByteArray.mk #[65, 61, 0xff]) == .error .notUtf8),
    ("dotenv: what line writes is read back, for awkward values and drawn ones",
      let vars := (awkward ++ drawn 300).zipIdx.map fun (v, i) => (s!"V_{i}", v)
      parsed (written vars) == .ok vars),
    ("dotenv: line leaves plain values unquoted and quotes the rest",
      line "A" "127.0.0.1" == "A=127.0.0.1" && line "A" "" == "A="
        && line "A" "two words" == "A=\"two words\"" && line "A" "a\nb\"" == "A=\"a\\nb\\\"\""),
    ("dotenv: a variable set in the process wins, even empty, else the file's is read",
      let file : Vars := [("A", "file"), ("B", "file"), ("C", "file")]
      let process : Vars := [("A", "process"), ("B", "")]
      layered (process.lookup "A") file "A" == some "process"
        && layered (process.lookup "B") file "B" == none
        && layered (process.lookup "C") file "C" == some "file"
        && layered (process.lookup "D") file "D" == none
        && read bareReader (process ++ file) matches .error [{ name := "APP_KEY", why := .unset }]),
    ("dotenv: the example lists each variable once, with its doc, marks and default",
      ex == "# The variables app reads, printed by `app --env-example` from its\n" ++
        "# `Environment.Reader`: regenerate it rather than edit it. Copy it to `.env`, which is not\n" ++
        "# committed, and fill it in. A variable set in the process wins over `.env`.\n\n" ++
        "# The address to listen on.\n# APP_HOST=127.0.0.1\n\n" ++
        "# A count.\n# On two lines.\n# APP_N=\n\n" ++
        "# The key.\n# Required. Secret: keep it out of the repository and logs.\nAPP_KEY=\n"),
    ("dotenv: the example reads back as its required variables set empty, and filled in as the defaults",
      parsed ex == .ok [("APP_KEY", "")]
        && parsed filled == .ok [("APP_HOST", "127.0.0.1"), ("APP_N", ""), ("APP_KEY", "")]),
    ("dotenv: the example of App.envReader reads back with nothing set",
      parsed (exampleFile "lanes" (describe (App.envReader .live))) == .ok []),
    ("App.envReader asks for the store's and live key's variables only where the app has them",
      let names (uses : App.Uses) := (describe (App.envReader uses)).map (·.name)
      let base := ["LANES_HOST", "LANES_ORIGIN", "LANES_IDLE_MS", "LANES_DRAIN_MS"]
      [App.Uses.server, .store, .live].all (fun u => names u == base ++ u.reads)
        && (read (App.envReader .server) [("DATABASE_URL", "sqlite:x.db"), ("LANES_LIVE_KEY",
          "0123456789abcdef0123456789abcdef")] |>.toOption |>.any fun env =>
            env.database.isNone && env.liveKey.isNone)),
    ("App.Uses.of: no store is server, whatever is watched; a store is live exactly when it watches a table",
      App.Uses.of true ["notes"] == .server && App.Uses.of false [] == .store
        && App.Uses.of false ["notes"] == .live),
    ("App.Config.checkEnv refuses an environment read for other Uses than the config's",
      let cfg : App.Config Unit Empty Db.NoCmd := { name := "t", writes := .unit }
      let stored : App.Config Unit Empty Db.NoCmd := { cfg with schema := liveSchema }
      let ok (c : App.Config Unit Empty Db.NoCmd) (u : App.Uses) :=
        (read (App.envReader u) []).toOption.any fun env => (c.checkEnv env).toBool
      cfg.uses == .server && stored.uses == .store
        && { stored with liveTables := ["notes"] }.uses == .live
        && ok cfg .server && !ok cfg .store && ok stored .store && !ok stored .server
        && !ok stored .live),
    ("Http.Origin.isSecure reads the scheme in any case, and only https",
      Http.Origin.isSecure "https://a.example" && Http.Origin.isSecure "HTTPS://a.example"
        && !Http.Origin.isSecure "http://a.example" && !Http.Origin.isSecure "https:/a.example"
        && !Http.Origin.isSecure "https:"),
    ("Sql.Schema.liveTables names the tables marked live, in order",
      liveSchema.liveTables == ["notes"] && Db.Sql.Schema.liveTables (liveSchema.take 1) == []) ]

/-- A name no environment sets. -/
def unset : String := "LANES_TEST_UNSET_9f3c1a"

/-- What `load` makes of `text` as its `.env`: the value, or the error's text. -/
def loadWith {α : Type} (r : Reader α) (text : String) (limits : Dotenv.Limits := {}) :
    IO (Except String α) := do
  let path := (← IO.FS.createTempDir) / ".env"
  IO.FS.writeFile path text
  try return .ok (← load r "test" [] { path, limits })
  catch e => return .error (toString e)
  finally IO.FS.removeDirAll (path.parent.getD path)

def live : IO (List (String × Bool)) := do
  let path ← IO.getEnv "PATH"
  let loaded ← load (opt (α := String) "PATH") "test" [] { path := s!"{unset}.env" }
  let failed ← try
      discard <| load (do let _ ← need (α := Nat) unset; secret unset) "test" []
        { path := s!"{unset}.env" }
      pure ""
    catch e => pure (toString e)
  let both : Reader (Option String × Option String) := do
    return (← opt "PATH", ← opt unset)
  let layered ← loadWith both s!"PATH=from-file\n{unset}=from-file\n"
  let broken ← loadWith both s!"{unset}=\"sk_live_hunter2\n"
  let large ← loadWith both s!"{unset}=1234567" { fileBytes := 8 }
  let fifo := (← IO.FS.createTempDir) / ".env"
  let made ← IO.Process.output { cmd := "mkfifo", args := #[fifo.toString] }
  let device ← try
      discard <| load both "test" [] { path := if made.exitCode == 0 then fifo else "/dev/null" }
      pure ""
    catch e => pure (toString e)
  IO.FS.removeDirAll (fifo.parent.getD fifo)
  let atLimit ← loadWith both s!"{unset}=123456789012345678901234567"
    { fileBytes := s!"{unset}=123456789012345678901234567".utf8ByteSize }
  let read ← vars ["PATH", unset]
  return [
    ("environment: load reads the process's environment", loaded == path),
    ("environment: vars reads the variables named that are set, as they are",
      read == (path.map ("PATH", ·)).toList),
    ("environment: load reads .env where the process sets nothing, and the process wins",
      layered == .ok (path, some "from-file")),
    ("environment: a malformed .env stops load with its line, not its value",
      match broken with
      | .error e => e.endsWith ".env:1: a quote is not closed on its line" && !e.contains "hunter2"
      | .ok _ => false),
    ("environment: a .env of the limit is read and one byte more is refused before it is read",
      (match large with | .error e => e.endsWith ".env: larger than 8 bytes" | .ok _ => false)
        && atLimit == .ok (path, some "123456789012345678901234567")),
    ("environment: a .env that is no regular file, a pipe or a device, is refused, not read",
      device.endsWith ".env: not a regular file" || device.endsWith "/dev/null: not a regular file"),
    ("environment: load fails naming every problem, one a line",
      failed == s!"test: the environment is not valid:\n  {unset} is not set\n  {unset} is not set") ]

end LanesTests.Environment
