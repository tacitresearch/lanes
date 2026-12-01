/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Messages between actors on `Cores.Runtime`: `benchCores <case> <args>`.

- `ring k tokens hops cores [spin_us]`: `k` actors in a ring, actor `i` on core `i * cores / k`,
  `tokens` tokens started spread over it, each passed `hops` times.
- `pingpong rounds [spin_us]`: two actors on two cores pass one token `rounds` times.
- `idle ms cores [spin_us] [gap_ms]`: started cores for `ms`, given a token of two hops every
  `gap_ms` (never for `0`); prints the CPU time spent.
-/

open Lanes

abbrev ringSig : Signature where
  Id := Nat
  Msg _ := Nat
  In := Nat × Nat
  Out := Unit

abbrev ringSys (k : Nat) : System ringSig where
  State _ := Unit
  actor i := {
    init := ()
    step := fun _ h => if h == 0 then ((), [.emit ()]) else ((), [.send ((i + 1) % k) (h - 1)])
    recover := fun s => (s, []) }
  accept x := ⟨x.1, x.2⟩

def finish (left : IO.Ref Nat) (done : IO.Promise Unit) : BaseIO Unit := do
  if (← left.modifyGet fun n => (n - 1, n - 1)) == 0 then done.resolve ()

def ring (k tokens hops cores spin_us : Nat) : IO Unit := do
  let left ← IO.mkRef tokens
  let done ← IO.Promise.new
  let rt ← Cores.Runtime.start (ringSys k) { cores, mail_max := 4 * tokens + 1024, spin_us }
    (fun i => i * cores / k) fun _ => finish left done
  for t in [0:tokens] do rt.input (t * k / tokens, hops)
  Parker.wait done.result!
  rt.stop

/-- User and system CPU time of the process, in microseconds, for a `CLK_TCK` of 100. -/
def cpuUs : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  let fields := ((stat.splitOn ") ").getD 1 "").splitOn " "
  let ticks := (fields.getD 11 "0").toNat! + (fields.getD 12 "0").toNat!
  return ticks * 10000

def idle (ms cores spin_us gap_ms : Nat) : IO Unit := do
  let rt ← Cores.Runtime.start (ringSys 2) { cores, spin_us } id fun _ => pure ()
  let before ← cpuUs
  if gap_ms == 0 then IO.sleep ms.toUInt32
  else for _ in [0:ms / gap_ms] do
    rt.input (0, 2)
    IO.sleep gap_ms.toUInt32
  let used ← cpuUs
  rt.stop
  IO.println s!"idle cpu {(used - before) / 1000} ms over {ms} ms"

def main (argv : List String) : IO UInt32 := do
  let b :: rest := argv | IO.eprintln "benchCores <case> <args>"; return 2
  let arg (i d : Nat) : Nat := (rest[i]?.map String.toNat!).getD d
  let start ← IO.monoNanosNow
  let msgs ← match b with
    | "ring" => ring (arg 0 1000) (arg 1 1000) (arg 2 1000) (arg 3 1) (arg 4 0); pure (arg 1 1000 * arg 2 1000)
    | "pingpong" => ring 2 1 (arg 0 100000) 2 (arg 1 0); pure (arg 0 100000)
    | "idle" => idle (arg 0 1000) (arg 1 4) (arg 2 0) (arg 3 0); pure 1
    | _ => IO.eprintln s!"unknown case {b}"; return 2
  let ns := (← IO.monoNanosNow) - start
  IO.println s!"{b} {rest} {ns / 1000000} ms {ns / max 1 msgs} ns/message"
  return 0
