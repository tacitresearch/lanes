/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing.Run
import Lanes.Testing.Wait

/-!
What the live tests share: a group of them run so that one that throws is a failure of its own;
a deadline, and a wait until something holds; a scratch path; a child process, a line it prints
and its exit; and the bytes a hex text spells.
-/

namespace LanesTests.Live

open Lanes Std Std.Async

def safely (name : String) (test : Async (List (String × Bool))) : IO (List (String × Bool)) := do
  try test.block
  catch e => return [(s!"{name}: threw {e}", false)]

def throws {α : Type} (action : Async α) : Async Bool := do
  try discard action; return false
  catch _ => return true

def within {α : Type} (ms : Nat) (action : Async α) : Async (Option α) :=
  Async.race (some <$> action) (do Async.sleep (.ofNat ms); return none)

export Lanes.Testing (waitFor)

/-- A path for a scratch file or directory no other test uses. -/
def scratch (name : String) : IO System.FilePath := do
  let dir := match (← IO.getEnv "TMPDIR").filter (!·.isEmpty),
      (← IO.getEnv "TEMP").filter (!·.isEmpty), (← IO.getEnv "TMP").filter (!·.isEmpty) with
    | some d, _, _ | none, some d, _ | none, none, some d => d
    | none, none, none => "/tmp"
  return System.FilePath.mk dir / s!"lanes-{name}-{← IO.monoNanosNow}"

/-- Wait for a child's exit, for at most `ms`; kill it if it has not. -/
def exitWithin {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (ms : Nat) :
    Async (Option UInt32) := do
  let waited ← IO.asTask (prio := .dedicated) child.wait
  let code ← within ms (await waited)
  if code.isNone then child.kill
  return code.bind (·.toOption)

/-- The next line of `out`, waited for at most `ms`. -/
def lineWithin (out : IO.FS.Handle) (ms : Nat) : Async String := do
  let line ← IO.asTask (prio := .dedicated) out.getLine
  return (((← within ms (await line)).bind (·.toOption)).getD "").trimAscii.toString

abbrev Piped : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .inherit }

/-- `lanesStopChild` with `args` (`LanesTests/StopChildMain.lean`), and the port it says it listens
on; `none`, and the child killed, if it says none within a minute. -/
def spawnChild (args : Array String) : Async (Option (IO.Process.Child Piped × UInt16)) := do
  let child ← IO.Process.spawn {
    cmd := ((← IO.appPath).parent.getD "." / "lanesStopChild").toString
    args, stdin := .piped, stdout := .piped }
  let some port := ((← lineWithin child.stdout 60000).dropPrefix? "listening ").bind
      (·.toString.toNat?) |
    child.kill
    return none
  return some (child, port.toUInt16)

/-- The bytes a hex text spells, in either case; empty if it spells none. -/
def hex (s : String) : ByteArray := (Bytes.unhex? s.toLower).getD .empty

end LanesTests.Live
