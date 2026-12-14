/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.New
import Std.Async.Process
import Std.Async.Signal

/-!
# `lanes dev`

Builds the application, starts it on `--memory`, and builds and starts it again when one of its
files changes, until SIGINT or SIGTERM.

What is decided is pure: which files are watched (`watched`), what changed between two looks at
them (`changes`), and the state machine (`step`, `built`) that turns what the loop saw into what
it does. The loop (`run`) only looks, sleeps, builds and starts.

- **Changes** are seen by comparing each watched file's modification time every
  `Config.pollMs`, with no watcher of the system. A change is acted on once no other has come for
  `Config.quietMs`, or `Config.waitMs` after the first, whichever is sooner, so a burst of saves
  is one build and a file written without end still gets one.
- **A build** first stops the running application, then runs `lake query <exe>`, which says where
  the executable is (its `exeName`, the system's extension). Its own write of `lake-manifest.json`,
  at the first build of an application, is no change to build again (`afterBuild`). When it fails,
  Lake's output is printed and nothing is served until the next change: an old build answering
  would look like the new one working. Stopping first also lets the build replace the binary on
  Windows, which cannot replace a file that runs.
- **An application that exits** by itself is started again after `Config.backoffMs`, doubled at
  each exit up to `Config.backoffMaxMs`; after `Config.exitsMax` exits with no change between, it
  is left stopped until the next change. An exit while a change waits to be built is said at once,
  and the build starts it.
- **The walk** enters no directory whose name starts with `.` and no link to a directory, and stops
  past `Config.filesMax` entries or `Config.depthMax` levels, saying which; nothing is served then.
- **Stopping** sends the application SIGTERM, lets it drain for `Config.stopMs`, then kills it.
  SIGINT and SIGTERM stop the application and `lanes dev`, which exits 0. Run by `lake exe`, which
  passes no signal on, so does the exit of `lake` (`parentWatch`); run otherwise, it may outlive
  what started it.
-/

namespace Lanes.Cli.Dev

/-- The bounds of `lanes dev`, each with what happens at it. -/
structure Config where
  /-- How often the files are looked at. -/
  pollMs : Nat := 250
  /-- A change is acted on once no other has come for this long … -/
  quietMs : Nat := 300
  /-- … or this long after the first, whichever is sooner. -/
  waitMs : Nat := 3000
  /-- The wait before the first start after an exit, doubled at each exit after it … -/
  backoffMs : Nat := 500
  /-- … up to this. -/
  backoffMaxMs : Nat := 8000
  /-- Exits with no change between, after which the application is left stopped. -/
  exitsMax : Nat := 5
  /-- How long a stopped application may drain before it is killed. -/
  stopMs : Nat := 10000
  /-- The most files and directories walked; with more, nothing is served. -/
  filesMax : Nat := 20000
  /-- The deepest directories are nested; deeper, nothing is served. -/
  depthMax : Nat := 64
  deriving Repr

/-- Whether a file, by its path relative to the application, is watched: none in a directory
whose name starts with `.` (`.lake`, `.git`), and no Markdown, which nothing builds. -/
def watched (path : String) : Bool :=
  let parts := (path.splitOn "/").filter (· != ".")
  !parts.any (·.startsWith ".") && !path.endsWith ".md"

/-- Each watched file with its modification time, in nanoseconds, sorted by path. -/
abbrev Snapshot := List (String × Int)

/-- The paths added, removed or modified between two snapshots, each sorted by path. -/
def changes : Snapshot → Snapshot → List String
  | [], new => new.map (·.1)
  | old, [] => old.map (·.1)
  | (p, t) :: old, (q, u) :: new =>
    if p == q then (if t == u then changes old new else p :: changes old new)
    else if p < q then p :: changes old ((q, u) :: new)
    else q :: changes ((p, t) :: old) new
termination_by old new => old.length + new.length

/-- The names of the executables a `lakefile.toml` declares (`[[lean_exe]]`), in order: the
targets `lake` builds, whatever their binaries are called (`exeName`). -/
def exeNames (lakefile : String) : List String :=
  (Toml.tables lakefile).filterMap fun (header, keys) =>
    if header == "[[lean_exe]]" then keys.lookup "name" else none

/-- The watched files after a build: as before it, so that a change made while it ran is built
after, but for `lake-manifest.json`, which the build itself writes when it resolves the
dependencies (the first build of an application `lanes new` made), as after it. -/
def afterBuild (before after : Snapshot) : Snapshot :=
  let manifest := "lake-manifest.json"
  let rest := before.filter (·.1 != manifest)
  match after.find? (·.1 == manifest) with
  | some entry => (rest ++ [entry]).mergeSort (·.1 ≤ ·.1)
  | none => rest

/-- What the application is doing. -/
inductive Phase where
  /-- It runs. -/
  | running
  /-- It exited, and starts again at this time. -/
  | startAt (ms : Nat)
  /-- It is stopped until a change: its build failed, or it exited `Config.exitsMax` times. -/
  | waiting
  deriving DecidableEq, Repr

/-- The changes seen and not yet built: when the first and the last came. -/
structure Pending where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  pending : Option Pending := none
  /-- Exits since the last build. -/
  exits : Nat := 0
  deriving DecidableEq, Repr

/-- What the loop saw at one look, at `now` milliseconds. -/
structure Seen where
  now : Nat
  /-- Whether a watched file changed since the last look. -/
  changed : Bool := false
  /-- The application's exit status, when it exited since the last look. -/
  exited : Option UInt32 := none
  deriving DecidableEq, Repr

/-- When an application that exited is started again. -/
inductive Restart where
  /-- After this many milliseconds, its backoff. -/
  | after (ms : Nat)
  /-- When the change already seen is built. -/
  | withChange
  /-- Not before a change: it exited `Config.exitsMax` times with no change between. -/
  | atChange
  deriving DecidableEq, Repr

/-- What the loop does next. -/
inductive Action where
  | nothing
  /-- Stop the application if it runs, build, then report to `built`. -/
  | build
  /-- Start the application again, unchanged. -/
  | start
  /-- Say that the application exited with this status, and when it starts again. -/
  | exited (code : UInt32) (restart : Restart)
  deriving DecidableEq, Repr

/-- The wait before the start after the `exits`-th exit: `backoffMs`, doubled at each exit, at most
`backoffMaxMs`. -/
def backoff (cfg : Config) (exits : Nat) : Nat :=
  min cfg.backoffMaxMs (cfg.backoffMs * 2 ^ min (exits - 1) 32)

/-- One look's step. An exit is said at once, and started again after its backoff, up to
`Config.exitsMax` exits, or with the change already seen. A change waits to be quiet
(`Config.quietMs`, at most `Config.waitMs`) and is then built. -/
def step (cfg : Config) (s : State) (seen : Seen) : State × Action :=
  let pending := match s.pending, seen.changed with
    | some p, true => some { p with last := seen.now }
    | some p, false => some p
    | none, true => some { first := seen.now, last := seen.now }
    | none, false => none
  match s.phase, seen.exited, pending with
  | .running, some code, some _ => ({ s with phase := .waiting, pending }, .exited code .withChange)
  | .running, some code, none =>
    let exits := s.exits + 1
    if cfg.exitsMax ≤ exits then
      ({ phase := .waiting, exits }, .exited code .atChange)
    else
      let wait := backoff cfg exits
      ({ phase := .startAt (seen.now + wait), exits }, .exited code (.after wait))
  | _, _, some p =>
    if cfg.quietMs ≤ seen.now - p.last || cfg.waitMs ≤ seen.now - p.first then
      ({ phase := .waiting, pending := none, exits := 0 }, .build)
    else ({ s with pending }, .nothing)
  | .startAt at_, _, none =>
    if at_ ≤ seen.now then ({ s with phase := .running }, .start) else (s, .nothing)
  | _, _, none => (s, .nothing)

/-- After a build: it runs when the build succeeded, else it waits for a change. -/
def built (ok : Bool) : State :=
  { phase := if ok then .running else .waiting }

/-! ## The loop -/

/-- A line of `lanes dev`'s own, flushed, so that it comes in order with the application's. -/
def say (line : String) (error : Bool := false) : IO Unit := do
  let out ← if error then IO.getStderr else IO.getStdout
  out.putStrLn line
  out.flush

/-- Each watched file under `root`, with its modification time, or why the walk stopped: more
than `Config.filesMax` entries met, watched or not, or directories nested deeper than
`Config.depthMax`. Directories whose names start with `.` are not entered, nor is a link to a
directory, which could loop; an entry that vanishes during the walk is left out. -/
def snapshot (cfg : Config) (root : System.FilePath) : IO (Except String Snapshot) := do
  let met ← IO.mkRef 0
  let seen ← IO.mkRef (#[] : Array (String × Int))
  let rec walk (fuel : Nat) (dir : System.FilePath) (rel : String) : ExceptT String IO Unit := do
    let some entries ← (liftM (some <$> dir.readDir) <|> pure none : IO (Option (Array IO.FS.DirEntry)))
      | return
    for entry in entries do
      if entry.fileName.startsWith "." then continue
      met.modify (· + 1)
      if cfg.filesMax < (← met.get) then
        throw s!"more than {cfg.filesMax} files and directories under {root}"
      let path := if rel.isEmpty then entry.fileName else s!"{rel}/{entry.fileName}"
      let look := fun (read : IO IO.FS.Metadata) => (some <$> read <|> pure none : IO (Option IO.FS.Metadata))
      let some link ← look entry.path.symlinkMetadata | continue
      let some info ← look entry.path.metadata | continue
      if info.type == .dir then
        if link.type == .symlink then continue
        match fuel with
        | 0 => throw s!"directories nested more than {cfg.depthMax} deep under {root}"
        | fuel + 1 => walk fuel entry.path path
      else if watched path then
        seen.modify (·.push (path, info.modified.sec * 1000000000 + info.modified.nsec.toNat))
  match ← (walk cfg.depthMax root "").run with
  | .error why => return .error why
  | .ok () => return .ok ((← seen.get).qsort (·.1 < ·.1)).toList

/-- SIGINT and SIGTERM, caught: the flag is set at either. Once one has come the waiters are let
go, so a second ends `lanes dev` at once, as `Lanes.awaitStopSignal` does. -/
def catchStop : IO (IO.Ref Bool) := do
  let flag ← IO.mkRef false
  let wanted := if System.Platform.isWindows then [Std.Async.Signal.sigint] else [.sigterm, .sigint]
  let waiters ← wanted.mapM (Std.Async.Signal.Waiter.mk · false)
  for waiter in waiters do
    discard <| IO.mapTask (t := ← waiter.wait) fun
      | .ok _ => do
        flag.set true
        for w in waiters do w.stop
      | .error _ => pure ()
  return flag

abbrev Child := IO.Process.Child {}

/-- Stop a child: SIGTERM, `Config.stopMs` to exit, then kill. -/
def stop {io : IO.Process.StdioConfig} (cfg : Config) (child : IO.Process.Child io) : IO Unit := do
  if (← child.tryWait).isSome then return
  -- SIGTERM, or on Windows, where there is none, termination.
  child.kill (force := false)
  let deadline := (← IO.monoMsNow) + cfg.stopMs
  while (← child.tryWait).isNone do
    if deadline ≤ (← IO.monoMsNow) then
      say (error := true) s!"lanes dev: the application did not stop within {cfg.stopMs} ms; killing it"
      child.kill
      discard child.wait
      return
    IO.sleep 50

/-- Run a child until it exits, or until the stop flag is set, when it is stopped: its status, or
`none` when stopped. A child that exits as the flag is set, as a build does at a Ctrl-C sent to
the whole terminal, was stopped. -/
def await {io : IO.Process.StdioConfig} (cfg : Config) (flag : IO.Ref Bool)
    (child : IO.Process.Child io) : IO (Option UInt32) := do
  repeat
    if let some code ← child.tryWait then
      return if ← flag.get then none else some code
    if ← flag.get then
      stop cfg child
      return none
    IO.sleep 50
  return none

/-- The executable a build made: the last line `lake query` writes, its output. -/
def queried (stdout : String) : Option System.FilePath :=
  ((stdout.splitOn "\n").map (·.trimAscii.toString)).reverse.find? (!·.isEmpty) |>.map .mk

/-- `lake query <exe>`, its log printed as it comes: the executable it built, `some none` when the
build failed, or `none` when stopped. Lake says where it put the executable (`exeName`, the
system's extension), so it is not guessed. -/
def build (cfg : Config) (flag : IO.Ref Bool) (root : System.FilePath) (exe : String) :
    IO (Option (Option System.FilePath)) := do
  say s!"lanes dev: building {exe}"
  -- The log goes to stderr, as it comes; stdout is the executable's path alone, a line, which
  -- the pipe holds until `lake` has exited. A build stopped leaves it unread: the compilers
  -- `lake` started may hold it open.
  let child ← IO.Process.spawn
    { cmd := "lake", args := #["query", exe], cwd := root, stdout := .piped }
  let some code ← await cfg flag child | return none
  if code == 0 then
    if let some path := queried (← child.stdout.readToEnd) then return some (some path)
    say (error := true) s!"lanes dev: `lake query {exe}` gave no executable; is `{exe}` a `[[lean_exe]]`?"
    return some none
  say (error := true) s!"lanes dev: the build failed (exit {code}); fix it and save: nothing is served \
    until it builds"
  return some none

def start (root binary : System.FilePath) (exe : String) (args : List String) : IO Child := do
  let child ← IO.Process.spawn
    { cmd := binary.toString, args := #["--memory"] ++ args.toArray, cwd := root }
  say s!"lanes dev: started {" ".intercalate (exe :: "--memory" :: args)} (pid {child.pid})"
  return child

/-- The loop of `run`, with the running application in `current`: its exit status. -/
def loop (cfg : Config) (flag : IO.Ref Bool) (current : IO.Ref (Option Child))
    (root : System.FilePath) (exe : String) (args : List String) : IO UInt32 := do
  let walkStopped := fun (why : String) => s!"lanes dev: {why}; nothing is served"
  let mut files := []
  let mut binary : Option System.FilePath := none
  let mut state : State := { phase := .waiting }
  let mut action := Action.build
  repeat
    if ← flag.get then return 0
    match action with
    | .build =>
      if let some c ← current.get then stop cfg c
      current.set none
      -- The files are looked at before the build, so that a change during it is built after.
      match ← snapshot cfg root with
      | .ok now => files := now
      | .error why => say (error := true) (walkStopped why); return 1
      let some made ← build cfg flag root exe | return 0
      match ← snapshot cfg root with
      | .ok now => files := afterBuild files now
      | .error why => say (error := true) (walkStopped why); return 1
      binary := made
      state := built made.isSome
      if let some path := made then current.set (some (← start root path exe args))
    | .start =>
      if let some path := binary then current.set (some (← start root path exe args))
    | .exited code restart =>
      current.set none
      say (error := true) <| s!"lanes dev: the application exited ({code}); " ++ match restart with
        | .after ms => s!"starting it in {ms} ms"
        | .withChange => "the change is built and started"
        | .atChange => s!"{cfg.exitsMax} exits with no change, so it starts at the next change"
    | .nothing => pure ()
    IO.sleep cfg.pollMs.toUInt32
    let now ← IO.monoMsNow
    let next ← match ← snapshot cfg root with
      | .ok next => pure next
      | .error why => say (error := true) (walkStopped why); return 1
    let changed := changes files next
    if let some path := changed.head? then
      say s!"lanes dev: {path} changed"
    files := next
    let exited ← match ← current.get with
      | some c => c.tryWait
      | none => pure none
    let (state', action') := step cfg state { now, changed := !changed.isEmpty, exited }
    state := state'
    action := action'
  return 0

/-- Whether `lanes dev` stops at its parent's exit, as `parentWatch` decides at its start. -/
inductive ParentWatch where
  /-- Not watched: `lanes dev` was not started by `lake exe`, so it may outlive what started it,
  as a command put in the background does. -/
  | none
  /-- `lake`, this process, ran it: it stops when its parent is another. -/
  | watch (pid : UInt64)
  /-- It was run by `lake exe` (`LAKE` is set) and its parent is already pid 1: `lake` exited
  before it looked. -/
  | gone
  deriving DecidableEq, Repr

/-- Whether to watch the parent, from whether `LAKE` is set (`lake exe` sets it, and so does
`lake env`, whose shell is no `lake`), the parent's pid, and the name of its command, when `ps`
said it. Only a parent that is `lake` is watched. -/
def parentWatch (lakeEnv : Bool) (parent : UInt64) (command : Option String) : ParentWatch :=
  let name := command.map fun c => ((c.trimAscii.toString.splitOn "/").getLast?.getD "")
  if name == some "lake" || name == some "lake.exe" then .watch parent
  else if lakeEnv && parent == 1 then .gone
  else .none

/-- The command of the process `pid`, as `ps` says it; `none` without `ps` (Windows). -/
def commandOf (pid : UInt64) : IO (Option String) := do
  let out ← try IO.Process.output { cmd := "ps", args := #["-o", "comm=", "-p", toString pid] }
    catch _ => return none
  return if out.exitCode == 0 then some out.stdout else none

/-- Set `flag` at once for `.gone`, and for `.watch` once the parent is another, looked at every
`Config.pollMs`: `lake exe lanes dev` does not pass a signal on, so a SIGTERM to `lake` would
otherwise leave `lanes dev` and the application running. -/
def watchParent (cfg : Config) (flag : IO.Ref Bool) : ParentWatch → IO Unit
  | .none => pure ()
  | .gone => do
    flag.set true
    try say (error := true) "lanes dev: `lake`, which ran it, already exited" catch _ => pure ()
  | .watch parent => discard <| IO.asTask (prio := .dedicated) do
    while !(← flag.get) do
      IO.sleep cfg.pollMs.toUInt32
      if (← Std.IO.Process.getParentId).toUInt64 != parent then
        flag.set true
        -- The parent may have held the other end of stderr; the stop does not wait on saying so.
        try say (error := true) s!"lanes dev: `lake`, which ran it (pid {parent}), exited"
        catch _ => pure ()

/-- `lanes dev` in `root`, serving the executable `exe` with `args` after `--memory`. Whatever ends
the loop, a signal, an error, or the exit of `lake` that ran it (`lakeEnv`: `LAKE` is set; see
`parentWatch`), the application is stopped before `lanes dev` exits. -/
def run (cfg : Config) (root : System.FilePath) (exe : String) (args : List String)
    (lakeEnv : Bool) : IO UInt32 := do
  let flag ← catchStop
  let parent := (← Std.IO.Process.getParentId).toUInt64
  watchParent cfg flag (parentWatch lakeEnv parent (← commandOf parent))
  let current ← IO.mkRef none
  let looped : IO UInt32 := do
    try loop cfg flag current root exe args catch e => do
      try say (error := true) s!"lanes dev: {e}" catch _ => pure ()
      pure 1
  -- However the loop ended, what waits on the flag (`watchParent`) ends and the application stops.
  tryFinally looped do
    flag.set true
    if let some c ← current.get then
      try stop cfg c catch e =>
        try say (error := true) s!"lanes dev: stopping the application: {e}" catch _ => pure ()
    try say "lanes dev: stopped" catch _ => pure ()

end Lanes.Cli.Dev
