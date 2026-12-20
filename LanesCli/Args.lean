/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Pure command-line argument parser for the `lanes` CLI. -/

namespace Lanes.Cli

inductive NewSourceOpt where
  | checkout
  | path (p : String)
  | rev (r : String)
  deriving DecidableEq, Repr

structure NewArgs where
  name : String
  dir : String
  source : NewSourceOpt
  deriving DecidableEq, Repr

structure LintArgs where
  path : String := "."
  fix : Bool := false
  json : Bool := false
  deriving DecidableEq, Repr

inductive SchemaDialect where
  | postgres
  | sqlite
  deriving DecidableEq, Repr

inductive SchemaBuiltin where
  | auth
  | jobs
  | once
  | announced
  | all
  deriving DecidableEq, Repr

inductive SchemaCommand where
  | help
  | initial (moduleName schemaName : String) (ids : Bool)
  | ddl (dialect : SchemaDialect) (builtin : SchemaBuiltin) (ifAbsent : Bool)
  | diff (beforePath afterPath : String)
  | check (dirPath : String)
  deriving DecidableEq, Repr

/-- A persistent database requires a deliberate choice on each invocation. -/
inductive DevStore where
  | memory
  | configured
  deriving DecidableEq, Repr

/-- The executable to serve and what to pass it. -/
structure DevArgs where
  exe : Option String := none
  appArgs : List String := []
  store : DevStore := .memory
  deriving DecidableEq, Repr

def DevArgs.childArgs (cfg : DevArgs) : List String :=
  match cfg.store with
  | .memory => "--memory" :: cfg.appArgs
  | .configured => cfg.appArgs

inductive Command where
  | help
  | new (args : NewArgs)
  | lint (args : LintArgs)
  | check (json : Bool)
  | stats
  | receipt (dir : String)
  | routes (dir : String)
  | dev (args : DevArgs)
  | schema (cmd : SchemaCommand)
  deriving DecidableEq, Repr

private def parseNewFlags (name : String) :
    List String → Option String → Option String → Option String → Except String NewArgs
  | [], dir, lanesPath, rev => do
    if lanesPath.isSome && rev.isSome then
      throw "lanes new: --lanes-path and --rev cannot be used together"
    let source := match lanesPath, rev with
      | some p, _ => .path p
      | none, some r => .rev r
      | none, none => .checkout
    return { name, dir := dir.getD name, source }
  | ["--dir"], _, _, _ => throw "lanes new: --dir requires a path"
  | "--dir" :: v :: rest, dir, lanesPath, rev => do
    if v.startsWith "-" then throw s!"lanes new: --dir requires a path, got flag '{v}'"
    if dir.isSome then throw "lanes new: duplicate flag '--dir'"
    parseNewFlags name rest (some v) lanesPath rev
  | ["--lanes-path"], _, _, _ => throw "lanes new: --lanes-path requires a path"
  | "--lanes-path" :: v :: rest, dir, lanesPath, rev => do
    if v.startsWith "-" then throw s!"lanes new: --lanes-path requires a path, got flag '{v}'"
    if lanesPath.isSome then throw "lanes new: duplicate flag '--lanes-path'"
    parseNewFlags name rest dir (some v) rev
  | ["--rev"], _, _, _ => throw "lanes new: --rev requires a revision"
  | "--rev" :: v :: rest, dir, lanesPath, rev => do
    if v.startsWith "-" then throw s!"lanes new: --rev requires a revision, got flag '{v}'"
    if rev.isSome then throw "lanes new: duplicate flag '--rev'"
    parseNewFlags name rest dir lanesPath (some v)
  | arg :: _, _, _, _ =>
    if arg.startsWith "-" then throw s!"lanes new: unknown flag '{arg}'"
    else throw s!"lanes new: unexpected argument '{arg}'"

def parseNew : List String → Except String NewArgs
  | [] => throw "lanes new: missing application name"
  | name :: rest =>
    if name.startsWith "-" then
      throw s!"lanes new: expected application name, got flag '{name}'"
    else
      parseNewFlags name rest none none none

private def parseLintFlags : List String → Option String → Bool → Bool → Except String LintArgs
  | [], path, fix, json => .ok { path := path.getD ".", fix, json }
  | "--fix" :: rest, path, _, json => parseLintFlags rest path true json
  | "--json" :: rest, path, fix, _ => parseLintFlags rest path fix true
  | arg :: rest, path, fix, json =>
    if arg.startsWith "-" then throw s!"lanes lint: unknown flag '{arg}'"
    else if path.isSome then throw s!"lanes lint: unexpected extra path '{arg}'"
    else parseLintFlags rest (some arg) fix json

def parseLint (args : List String) : Except String LintArgs :=
  parseLintFlags args none false false

private def parseCheckFlags : List String → Bool → Except String Bool
  | [], json => .ok json
  | "--json" :: rest, _ => parseCheckFlags rest true
  | arg :: _, _ =>
    if arg.startsWith "-" then throw s!"lanes check: unknown flag '{arg}'"
    else throw s!"lanes check: unexpected argument '{arg}'"

def parseCheck (args : List String) : Except String Bool :=
  parseCheckFlags args false

def parseStats : List String → Except String Unit
  | [] => .ok ()
  | arg :: _ =>
    if arg.startsWith "-" then throw s!"lanes stats: unknown flag '{arg}'"
    else throw s!"lanes stats: unexpected argument '{arg}'"

private def parseSchemaDdlFlags :
    List String → SchemaDialect → SchemaBuiltin → Bool → Except String SchemaCommand
  | [], dialect, builtin, ifAbsent => .ok (.ddl dialect builtin ifAbsent)
  | ["--dialect"], _, _, _ => throw "lanes schema ddl: --dialect requires postgres or sqlite"
  | "--dialect" :: "postgres" :: rest, _, builtin, ifAbsent =>
    parseSchemaDdlFlags rest .postgres builtin ifAbsent
  | "--dialect" :: "sqlite" :: rest, _, builtin, ifAbsent =>
    parseSchemaDdlFlags rest .sqlite builtin ifAbsent
  | "--dialect" :: v :: _, _, _, _ =>
    throw s!"lanes schema ddl: unknown dialect '{v}' (expected postgres or sqlite)"
  | ["--builtin"], _, _, _ => throw "lanes schema ddl: --builtin requires auth, jobs, once, announced, or all"
  | "--builtin" :: "auth" :: rest, dialect, _, ifAbsent =>
    parseSchemaDdlFlags rest dialect .auth ifAbsent
  | "--builtin" :: "jobs" :: rest, dialect, _, ifAbsent =>
    parseSchemaDdlFlags rest dialect .jobs ifAbsent
  | "--builtin" :: "once" :: rest, dialect, _, ifAbsent =>
    parseSchemaDdlFlags rest dialect .once ifAbsent
  | "--builtin" :: "announced" :: rest, dialect, _, ifAbsent =>
    parseSchemaDdlFlags rest dialect .announced ifAbsent
  | "--builtin" :: "all" :: rest, dialect, _, ifAbsent =>
    parseSchemaDdlFlags rest dialect .all ifAbsent
  | "--builtin" :: v :: _, _, _, _ =>
    throw s!"lanes schema ddl: unknown builtin '{v}' (expected auth, jobs, once, announced, or all)"
  | "--if-not-exists" :: rest, dialect, builtin, _ =>
    parseSchemaDdlFlags rest dialect builtin true
  | arg :: _, _, _, _ =>
    if arg.startsWith "-" then throw s!"lanes schema ddl: unknown flag '{arg}'"
    else throw s!"lanes schema ddl: unexpected argument '{arg}'"

/-- The preview imports a built module and reads a declaration. Accept only ordinary
qualified identifiers in the two positions that become Lean syntax. -/
private def qualified (name : String) : Bool :=
  0 < name.length && name.length ≤ 256 && (name.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: rest => c.isAlpha && rest.all (fun x => x.isAlphanum || x == '_')

def parseSchema : List String → Except String SchemaCommand
  | [] | ["help"] | ["--help"] | ["-h"] => .ok .help
  | "initial" :: mod :: decl :: rest =>
    if qualified mod && qualified decl && (rest.isEmpty || rest == ["--ids"]) then
      .ok (.initial mod decl (!rest.isEmpty))
    else .error "lanes schema initial: expected <Module> <qualified.schema> [--ids]"
  | "initial" :: _ => .error "lanes schema initial: expected <Module> <qualified.schema> [--ids]"
  | "ddl" :: rest => parseSchemaDdlFlags rest .postgres .all false
  | "diff" :: [a, b] => .ok (.diff a b)
  | "diff" :: _ => throw "lanes schema diff: expected <before.sql> <after.sql>"
  | "check" :: [dir] => .ok (.check dir)
  | "check" :: _ => throw "lanes schema check: expected <migrations-dir>"
  | arg :: _ =>
    if arg.startsWith "-" then throw s!"lanes schema: unknown flag '{arg}'"
    else throw s!"lanes schema: unknown subcommand '{arg}'"

/-- `[--app] <dir>`, `.` when none, for `lanes receipt` and `lanes routes` (`command`). -/
def parseAppDir (command : String) : List String → Except String String
  | [] => .ok "."
  | ["--app"] => throw s!"lanes {command}: --app requires a directory path"
  | ["--app", dir] =>
    if dir.startsWith "-" then throw s!"lanes {command}: --app requires a path, got flag '{dir}'"
    else .ok dir
  | [dir] =>
    if dir.startsWith "-" then throw s!"lanes {command}: unknown flag '{dir}'"
    else .ok dir
  | arg :: _ =>
    if arg.startsWith "-" then throw s!"lanes {command}: unknown flag '{arg}'"
    else throw s!"lanes {command}: unexpected argument '{arg}'"

private def parseDevFlags : List String → DevArgs → Except String DevArgs
  | [], a => .ok a
  | "--" :: rest, a =>
    if a.store == .configured && rest.contains "--memory" then
      throw "lanes dev: --configured-store conflicts with --memory"
    else .ok { a with appArgs := rest }
  | "--configured-store" :: rest, a =>
    if a.store == .configured then throw "lanes dev: duplicate flag '--configured-store'"
    else parseDevFlags rest { a with store := .configured }
  | ["--exe"], _ => throw "lanes dev: --exe requires the name of an executable"
  | "--exe" :: v :: rest, a => do
    if v.startsWith "-" then throw s!"lanes dev: --exe requires a name, got flag '{v}'"
    if a.exe.isSome then throw "lanes dev: duplicate flag '--exe'"
    parseDevFlags rest { a with exe := some v }
  | arg :: _, _ =>
    if arg.startsWith "-" then throw s!"lanes dev: unknown flag '{arg}'"
    else throw s!"lanes dev: unexpected argument '{arg}' (the application's go after `--`)"

def parseDev (args : List String) : Except String DevArgs :=
  parseDevFlags args {}

def parseArgs : List String → Except String Command
  | [] | ["--help"] | ["-h"] | ["help"] => .ok .help
  | "new" :: rest => .new <$> parseNew rest
  | "lint" :: rest => .lint <$> parseLint rest
  | "check" :: rest => .check <$> parseCheck rest
  | "stats" :: rest => do parseStats rest; return .stats
  | "receipt" :: rest => .receipt <$> parseAppDir "receipt" rest
  | "routes" :: rest => .routes <$> parseAppDir "routes" rest
  | "dev" :: rest => .dev <$> parseDev rest
  | "schema" :: rest => .schema <$> parseSchema rest
  | arg :: _ =>
    if arg.startsWith "-" then throw s!"lanes: unknown flag '{arg}'"
    else throw s!"lanes: unknown command '{arg}'"

end Lanes.Cli
