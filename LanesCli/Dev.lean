/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.New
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
- **A build** first stops the running application, then runs `lake build <exe>`. When it fails,
  Lake's output is printed and nothing is served until the next change: an old build answering
  would look like the new one working. Stopping first also lets the build replace the binary on
  Windows, which cannot replace a file that runs.
- **An application that exits** by itself is started again after `Config.backoffMs`, doubled at
  each exit up to `Config.backoffMaxMs`; after `Config.exitsMax` exits with no change between, it
  is left stopped until the next change.
- **Stopping** sends the application SIGTERM, lets it drain for `Config.stopMs`, then kills it.
  SIGINT and SIGTERM stop the application and `lanes dev`, which exits 0.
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
  /-- The most files watched; with more, `lanes dev` refuses to start. -/
  filesMax : Nat := 20000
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

/-- What the loop does next. -/
inductive Action where
  | nothing
  /-- Stop the application if it runs, build, then report to `built`. -/
  | build
  /-- Start the application again, unchanged. -/
  | start
  /-- Say that the application exited with this status, and that it starts again after this many
  milliseconds, or, with `none`, not before a change. -/
  | exited (code : UInt32) (restartIn : Option Nat)
  deriving DecidableEq, Repr

/-- The wait before the start after the `exits`-th exit: `backoffMs`, doubled at each exit, at most
`backoffMaxMs`. -/
def backoff (cfg : Config) (exits : Nat) : Nat :=
  min cfg.backoffMaxMs (cfg.backoffMs * 2 ^ min (exits - 1) 32)

/-- One look's step. A change waits to be quiet (`Config.quietMs`, at most `Config.waitMs`) and is
then built; an exit is started again after its backoff, up to `Config.exitsMax` exits. -/
def step (cfg : Config) (s : State) (seen : Seen) : State × Action :=
  let pending := match s.pending, seen.changed with
    | some p, true => some { p with last := seen.now }
    | some p, false => some p
    | none, true => some { first := seen.now, last := seen.now }
    | none, false => none
  match pending with
  | some p =>
    if cfg.quietMs ≤ seen.now - p.last || cfg.waitMs ≤ seen.now - p.first then
      ({ phase := .waiting, pending := none, exits := 0 }, .build)
    else ({ s with pending }, .nothing)
  | none =>
    match s.phase, seen.exited with
    | .running, some code =>
      let exits := s.exits + 1
      if cfg.exitsMax ≤ exits then
        ({ phase := .waiting, exits }, .exited code none)
      else
        let wait := backoff cfg exits
        ({ phase := .startAt (seen.now + wait), exits }, .exited code (some wait))
    | .startAt at_, _ =>
      if at_ ≤ seen.now then ({ s with phase := .running }, .start) else (s, .nothing)
    | _, _ => (s, .nothing)

/-- After a build: it runs when the build succeeded, else it waits for a change. -/
def built (ok : Bool) : State :=
  { phase := if ok then .running else .waiting }

/-! ## The loop -/

/-- A line of `lanes dev`'s own, flushed, so that it comes in order with the application's. -/
def say (line : String) (error : Bool := false) : IO Unit := do
  let out ← if error then IO.getStderr else IO.getStdout
  out.putStrLn line
  out.flush

/-- Each watched file under `root`, with its modification time: `none` when the walk meets more
than `Config.filesMax` entries, watched or not. Directories whose names start with `.` are not
entered, and an entry that vanishes during the walk is left out. -/
def snapshot (cfg : Config) (root : System.FilePath) : IO (Option Snapshot) := do
  let met ← IO.mkRef 0
  let seen ← IO.mkRef (#[] : Array (String × Int))
  let rec walk (fuel : Nat) (dir : System.FilePath) (rel : String) : IO Bool := do
    let some entries ← (some <$> dir.readDir) <|> pure none | return true
    for entry in entries do
      if entry.fileName.startsWith "." then continue
      met.modify (· + 1)
      if cfg.filesMax < (← met.get) then return false
      let path := if rel.isEmpty then entry.fileName else s!"{rel}/{entry.fileName}"
      let some info ← (some <$> entry.path.metadata) <|> pure none | continue
      if info.type == .dir then
        match fuel with
        | 0 => return false
        | fuel + 1 => unless ← walk fuel entry.path path do return false
      else if watched path then
        seen.modify (·.push (path, info.modified.sec * 1000000000 + info.modified.nsec.toNat))
    return true
  unless ← walk 64 root "" do return none
  return some ((← seen.get).qsort (·.1 < ·.1)).toList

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
def stop (cfg : Config) (child : Child) : IO Unit := do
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
def await (cfg : Config) (flag : IO.Ref Bool) (child : Child) : IO (Option UInt32) := do
  repeat
    if let some code ← child.tryWait then
      return if ← flag.get then none else some code
    if ← flag.get then
      stop cfg child
      return none
    IO.sleep 50
  return none

/-- `lake build <exe>`, its output printed as it comes: whether it built, or `none` when stopped. -/
def build (cfg : Config) (flag : IO.Ref Bool) (root : System.FilePath) (exe : String) :
    IO (Option Bool) := do
  say s!"lanes dev: building {exe}"
  let child ← IO.Process.spawn { cmd := "lake", args := #["build", exe], cwd := root }
  let some code ← await cfg flag child | return none
  if code == 0 then return some true
  say (error := true) s!"lanes dev: the build failed (exit {code}); fix it and save: nothing is served \
    until it builds"
  return some false

def start (root : System.FilePath) (exe : String) (args : List String) : IO Child := do
  let child ← IO.Process.spawn
    { cmd := (root / ".lake" / "build" / "bin" / exe).toString, args := #["--memory"] ++ args.toArray,
      cwd := root }
  say s!"lanes dev: started {" ".intercalate (exe :: "--memory" :: args)} (pid {child.pid})"
  return child

/-- The loop of `run`, with the running application in `current`: its exit status. -/
def loop (cfg : Config) (flag : IO.Ref Bool) (current : IO.Ref (Option Child))
    (root : System.FilePath) (exe : String) (args : List String) : IO UInt32 := do
  let tooMany := s!"lanes dev: more than {cfg.filesMax} files under {root}; nothing is served"
  let mut files := []
  let mut state : State := { phase := .waiting }
  let mut action := Action.build
  repeat
    if ← flag.get then return 0
    match action with
    | .build =>
      if let some c ← current.get then stop cfg c
      current.set none
      -- The files are looked at before the build, so that a change during it is built after.
      let some now ← snapshot cfg root | do say (error := true) tooMany; return 1
      files := now
      let some ok ← build cfg flag root exe | return 0
      state := built ok
      if ok then current.set (some (← start root exe args))
    | .start => current.set (some (← start root exe args))
    | .exited code restartIn =>
      current.set none
      match restartIn with
      | some ms => say (error := true) s!"lanes dev: the application exited ({code}); starting it in {ms} ms"
      | none => say (error := true) s!"lanes dev: the application exited ({code}) {cfg.exitsMax} times; \
          starting it at the next change"
    | .nothing => pure ()
    IO.sleep cfg.pollMs.toUInt32
    let now ← IO.monoMsNow
    let some next ← snapshot cfg root | do say (error := true) tooMany; return 1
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

/-- `lanes dev` in `root`, serving the executable `exe` with `args` after `--memory`. Whatever ends
the loop, a signal or an error, the application is stopped before `lanes dev` exits. -/
def run (cfg : Config) (root : System.FilePath) (exe : String) (args : List String) : IO UInt32 := do
  let flag ← catchStop
  let current ← IO.mkRef none
  let status ← try loop cfg flag current root exe args catch e => do
    say (error := true) s!"lanes dev: {e}"
    pure 1
  if let some c ← current.get then
    try stop cfg c catch e => say (error := true) s!"lanes dev: stopping the application: {e}"
  say "lanes dev: stopped"
  return status

end Lanes.Cli.Dev
