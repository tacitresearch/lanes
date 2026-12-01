/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Concurrency next to `bench/go/lang/main.go`: `benchLangPar <bench> <n> [args]`.

- `skynet n`: a tree of tasks with `n` leaves, ten children a node, summed.
- `ring-<way> k tokens hops [cores] [place]`: `k` actors in a ring, `tokens` tokens started on
  actors spread over it, each passed `hops` times. `way` is `tasks` (a `Std.Channel` an actor,
  drained by `Channel.forAsync` on Lean's task manager), `threads` (a dedicated thread an actor,
  blocking on its channel) or `cores` (Lanes' `Cores.Runtime`, `cores` threads, actor `i` on
  core `i % cores` for `place` 0, on core `i * cores / k` for `place` 1).
-/

open Lanes

def skynet (num size : Nat) : Task Nat :=
  if h : size ≤ 1 then Task.spawn fun _ => num
  else
    let sub := size / 10
    have : sub < size := by omega
    let kids := (List.range 10).attach.map fun ⟨i, _⟩ => skynet (num + i * sub) sub
    Task.mapList (fun xs => xs.foldl (· + ·) 0) kids
termination_by size

/-- Count a finished token; resolve `done` with the last. -/
def finish (left : IO.Ref Nat) (done : IO.Promise Unit) : BaseIO Unit := do
  if (← left.modifyGet fun n => (n - 1, n - 1)) == 0 then done.resolve ()

def ringTasks (k tokens hops : Nat) : IO Unit := do
  let boxes ← (Array.range k).mapM fun _ => Std.Channel.new (α := Nat)
  let spare ← Std.Channel.new (α := Nat)
  let box (i : Nat) := boxes.getD i spare
  let left ← IO.mkRef tokens
  let done ← IO.Promise.new
  for i in [0:k] do
    let next := box ((i + 1) % k)
    discard <| (box i).forAsync fun h => do
      if h == 0 then finish left done else discard <| next.send (h - 1)
  for t in [0:tokens] do discard <| (box (t * k / tokens)).send hops
  IO.wait done.result!

def ringThreads (k tokens hops : Nat) : IO Unit := do
  let boxes ← (Array.range k).mapM fun _ => Std.Channel.new (α := Nat)
  let spare ← Std.Channel.new (α := Nat)
  let box (i : Nat) := boxes.getD i spare
  let left ← IO.mkRef tokens
  let done ← IO.Promise.new
  for i in [0:k] do
    let mine := (box i).sync
    let next := (box ((i + 1) % k)).sync
    discard <| IO.asTask (prio := .dedicated) do
      repeat
        let h ← mine.recv
        if h == 0 then finish left done else next.send (h - 1)
  for t in [0:tokens] do discard <| (box (t * k / tokens)).send hops
  IO.wait done.result!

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

def ringCores (k tokens hops cores place : Nat) : IO Unit := do
  let left ← IO.mkRef tokens
  let done ← IO.Promise.new
  let home : Nat → Nat := if place == 0 then id else fun i => i * cores / k
  let rt ← Cores.Runtime.start (ringSys k) { cores, mail_max := 4 * tokens + 1024 } home
    fun _ => finish left done
  for t in [0:tokens] do rt.input (t * k / tokens, hops)
  Parker.wait done.result!
  rt.stop

def main (argv : List String) : IO UInt32 := do
  let b :: n :: rest := argv | IO.eprintln "benchLangPar <bench> <n> [args]"; return 2
  let n := n.toNat!
  let arg (i d : Nat) : Nat := (rest[i]?.map String.toNat!).getD d
  let start ← IO.monoNanosNow
  let sum ← match b with
    | "skynet" => pure (skynet 0 n).get
    | "ring-tasks" => ringTasks n (arg 0 1) (arg 1 1); pure (arg 0 1 * arg 1 1)
    | "ring-threads" => ringThreads n (arg 0 1) (arg 1 1); pure (arg 0 1 * arg 1 1)
    | "ring-cores" => ringCores n (arg 0 1) (arg 1 1) (arg 2 1) (arg 3 0); pure (arg 0 1 * arg 1 1)
    | _ => IO.eprintln s!"unknown benchmark {b}"; return 2
  let ms := ((← IO.monoNanosNow) - start) / 100000
  IO.println s!"{b} {n} {ms / 10}.{ms % 10} {sum}"
  IO.Process.exit 0
