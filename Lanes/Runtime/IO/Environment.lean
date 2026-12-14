/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Dotenv

/-!
A reader of the environment (`Lanes/Lib/Environment.lean`) run on the process's, beside a `.env`
file in the working directory when there is one (`Lanes/Lib/Dotenv.lean`): each variable it asks
for is read with `IO.getEnv`, and from the file when the process does not set it
(`Dotenv.layered`, which is reading the process's variables before the file's,
`Dotenv.get_append`), through the same `Reader.runIn` as the model. Read once, at start, and
passed on.

Use `Environment.load setup "<app>" args` once at the start of `main` (`Lanes.Lib.Environment`).
Instead of: `IO.getEnv` where a value is needed, or a `.env` parser of the application's own.
-/

@[expose] public section

namespace Lanes.Environment

variable {α : Type}

/-- The file `load` reads beside the process's environment, and its bounds. -/
structure DotenvFile where
  /-- Relative to the working directory. -/
  path : System.FilePath := ".env"
  limits : Dotenv.Limits := {}

/-- The one argument on which `load` prints the reader's `.env.example` and ends the program. -/
def exampleFlag : String := "--env-example"

/-- At most `limit + 1` bytes of `handle`, so that a larger file is known to be larger without
being read whole. A short read is read on from, to the end. -/
def readAtMost (handle : IO.FS.Handle) (limit : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  -- Each turn reads a byte or more, or ends: `limit + 2` turns reach the end or the bound.
  for _ in [0:limit + 2] do
    if bytes.size > limit then break
    let chunk ← handle.read (min 4096 (limit + 1 - bytes.size)).toUSize
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

/-- The variables of the file at `path`, none when there is none, or why it is refused, which
shows no value. Only a regular file is read, and no more of it than `limits.fileBytes` and a byte,
so a device or a pipe named `.env` is refused rather than read without end. A file that cannot be
read (its mode, a race) is refused with the system's reason. -/
def readDotenv (path : System.FilePath) (limits : Dotenv.Limits) : IO (Except String (Option Vars)) := do
  unless ← path.pathExists do return .ok none
  let read : IO (Except String (Option Vars)) := do
    unless (← path.metadata).type == .file do return .error s!"{path}: not a regular file"
    let bytes ← IO.FS.withFile path .read fun handle => readAtMost handle limits.fileBytes
    match Dotenv.parse bytes limits with
    | .ok vars => return .ok (some vars)
    | .error e => return .error (e.render path.toString)
  match ← read.toBaseIO with
  | .ok result => return result
  | .error e => return .error s!"{path}: {e}"

/-- The variables of `names` the process's environment sets, read once, for a pure reader of
`Vars` such as `SigV4.credentialsOf?`. The `.env` file is not read. -/
def vars (names : List String) : IO Vars :=
  names.filterMapM fun name => return (← IO.getEnv name).map (name, ·)

/-- The configuration `r` reads from the process's environment and the `.env` file in the working
directory, where a variable the process sets, even empty, wins over the file's
(`Dotenv.get_append`). A file present is said on stderr with how many of the variables read came
from it, and the names in it `r` does not read; never a value. An error, one problem a line,
names every variable that is unset or not valid, or the file's line that is malformed, and shows
no secret.

When `args` is `[exampleFlag]`, it prints `r`'s `.env.example` (`Dotenv.exampleFile`) and ends
the program instead, reading neither: a program reads its environment once, with one reader, so
that the file lists every variable it reads. -/
@[no_expose] def load (r : Reader α) (program : String) (args : List String)
    (dotenv : DotenvFile := {}) : IO α := do
  if args == [exampleFlag] then
    IO.print (Dotenv.exampleFile program (describe r))
    (← IO.getStdout).flush
    IO.Process.exit 0
  let cwd ← IO.currentDir
  let path := if dotenv.path.isAbsolute then dotenv.path else cwd / dotenv.path
  let file ← match ← readDotenv path dotenv.limits with
    | .ok file => pure file
    | .error why => throw (IO.userError s!"{program}: not started: {why}")
  let asked ← IO.mkRef ([] : List (String × Option String))
  let result ← r.runIn fun name => do
    let process ← IO.getEnv name
    asked.modify ((name, process) :: ·)
    return Dotenv.layered process (file.getD []) name
  if let some vars := file then
    let (came, unread) := Dotenv.report (← asked.get).reverse vars
    IO.eprintln s!"{program}: {came} of the variables read came from {path}"
    unless unread.isEmpty do
      IO.eprintln s!"{program}: {path} sets {", ".intercalate unread}, which {program} does not read"
  match result.outcome with
  | .ok a => return a
  | .error ps =>
    throw (IO.userError (s!"{program}: the environment is not valid:\n" ++
      "\n".intercalate (ps.map fun p => s!"  {p.render}")))

end Lanes.Environment
