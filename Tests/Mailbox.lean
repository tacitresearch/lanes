/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The mailbox between cores (`Lanes/Runtime/Mailbox.lean`): a model check of its wake, and live
runs of `Lanes.Mailbox` over a pipe.

The check runs two posters and one drainer, as `Mailbox.send` and a core's loop perform them:
a post decides (`Mailbox.post`) and then wakes, as two transitions; the drainer sleeps until the
pipe has a byte, reads every byte, then drains; or a turn its loop takes for other work drains
without reading the pipe. The pipe holds one byte, so a wake may find it
full. No drainer sleeps on an empty pipe while the box holds a post that no poster still owes a
wake for, and every post is drained once, in order.
-/

namespace Tests.Mailbox

open Lanes Lanes.Check

inductive Phase where
  | asleep
  | read
  | drain
  deriving BEq, Hashable, Repr

structure St where
  box : Mailbox.Box (Nat × Nat)
  /-- Bytes in the pipe, at most one. -/
  pipe : Nat := 0
  phase : Phase := .asleep
  /-- How many each poster has posted, and whether it owes a wake. -/
  sent : List Nat := [0, 0]
  owes : List Bool := [false, false]
  /-- What the drainer has, in the order it drained. -/
  got : List (Nat × Nat) := []
  /-- What the box took, in the order it took it. -/
  taken : List (Nat × Nat) := []
  refused : Bool := false
  full : Bool := false
  quiet : Bool := false
  deriving BEq, Hashable

def bounds : Mailbox.Bounds := { inputs_max := 2, mail_max := 1 }

def posts : Nat := 2

def kind (x : Nat × Nat) : Mailbox.Kind :=
  if x.1 = 0 then .input else .mail

def postBy (s : St) (k : Nat) : List (String × St) :=
  let n := s.sent.getD k 0
  if n ≥ posts || s.owes.getD k false then [] else
    let x := (k, n)
    match Mailbox.post bounds (kind x) x s.box with
    | (.taken wake, box) =>
      [("post", { s with box, sent := s.sent.set k (n + 1), owes := s.owes.set k wake
                         taken := s.taken ++ [x]
                         quiet := s.quiet || !wake })]
    | (_, _) => [("refuse", { s with sent := s.sent.set k (n + 1), refused := true })]

def wakeBy (s : St) (k : Nat) : List (String × St) :=
  if !s.owes.getD k false then [] else
    [("wake", { s with owes := s.owes.set k false, pipe := 1, full := s.full || s.pipe == 1 })]

def drainer (s : St) : List (String × St) :=
  match s.phase with
  | .asleep =>
    [("turn", { s with phase := .drain })] ++
      if s.pipe == 0 then [] else [("wakes", { s with phase := .read })]
  | .read => [("read", { s with pipe := 0, phase := .drain })]
  | .drain =>
    let (posts, box) := Mailbox.drain s.box
    [("drain", { s with box, got := s.got ++ posts, phase := .asleep })]

def model : Lanes.Check.Model St String where
  init := [{ box := {} }]
  next s := postBy s 0 ++ postBy s 1 ++ wakeBy s 0 ++ wakeBy s 1 ++ drainer s

/-- What poster `k` posted that was taken, in order, is what the drainer has of `k` followed by
what the box holds of `k`. -/
def inOrder (s : St) (k : Nat) : Bool :=
  (s.got ++ s.box.toList).filter (·.1 == k) == s.taken.filter (·.1 == k)

def properties : List (Property St) :=
  [ .always "no drainer sleeps on an empty pipe while the box holds a post no wake is owed for"
      fun s => !(s.phase == .asleep && s.pipe == 0 && s.owes.all (!·)) || s.box.posts.isEmpty,
    .always "each poster's posts are drained once, in order" fun s => inOrder s 0 && inOrder s 1,
    .always "the box counts its posts by kind and holds no more than its bounds" fun s =>
      s.box.inputs == s.box.posts.countP (kind · == .input)
        && s.box.mail == s.box.posts.countP (kind · == .mail)
        && s.box.inputs ≤ bounds.inputs_max && s.box.mail ≤ bounds.mail_max,
    .sometimes "a post is refused at the bound" (·.refused),
    .sometimes "a wake finds the pipe full" (·.full),
    .sometimes "a post owes no wake: the box held one already" (·.quiet),
    .sometimes "every post is drained" fun s =>
      s.sent.all (· == posts) && s.box.posts.isEmpty && s.owes.all (!·) && s.got.length ≥ 3 ]

def check : Bool :=
  let r := search model properties
  r.ok && r.witnesses.length == 4

/-- `posters` threads each post `each` messages while this thread drains, waking only on the
pipe, with no timeout but the deadline: each poster's messages arrive once, in order, and no
wait ends but by a wake. -/
def concurrent (posters each : Nat) : IO Bool := do
  let ends ← Loop.pipe
  if ends == Loop.broken then return false
  let (wake, waker) := (ends.toUInt32, (ends >>> 32).toUInt32)
  let loop ← Loop.new
  discard <| Loop.add loop wake
  let mb : Lanes.Mailbox (Nat × Nat) ←
    Lanes.Mailbox.new { mail_max := posters * each } (discard <| Loop.give waker 0)
  let tasks ← (List.range posters).mapM fun k => IO.asTask (prio := .dedicated) do
    for n in [0:each] do discard <| mb.send .mail (k, n)
  let mut next := Array.replicate posters 0
  let mut ok := true
  let mut events := ByteArray.emptyWithCapacity 64
  let deadline := (← IO.monoMsNow) + 20000
  while next.toList.any (· < each) && (← IO.monoMsNow) < deadline do
    let now ← IO.monoMsNow
    events ← Loop.wait loop events (deadline - now).toUInt32
    if events.isEmpty then
      ok := false
      break
    repeat
      let got ← Loop.receive wake
      if got == Loop.failed || got == Loop.ended then break
    for (k, n) in ← mb.take do
      ok := ok && next[k]! == n
      next := next.set! k (n + 1)
  for t in tasks do discard <| IO.wait t
  Loop.close wake
  Loop.close waker
  Loop.close loop
  return ok && next.toList.all (· == each)

/-- A box that is never drained refuses an input past `inputs_max` and overflows past
`mail_max`, waking only on its first post. -/
def bounded : IO Bool := do
  let wakes ← IO.mkRef 0
  let mb : Lanes.Mailbox Nat ← Lanes.Mailbox.new { inputs_max := 2, mail_max := 1 } (wakes.modify (· + 1))
  let answers ← [(Mailbox.Kind.input, 1), (.input, 2), (.input, 3), (.mail, 4), (.mail, 5)].mapM
    fun (k, x) => mb.send k x
  let taken ← mb.take
  let after ← mb.send .input 6
  return answers == [.taken true, .taken false, .refused, .taken false, .overflow]
    && taken == [1, 2, 4] && after == .taken true && (← wakes.get) == 2

def tests : List (String × Bool) :=
  [("mailbox: two posters and a drainer lose no wake and drain each post once, in order", check)]

def live : IO (List (String × Bool)) := do
  return [ ("mailbox: refuses an input past its bound and overflows past its mail's", ← bounded),
           ("mailbox: four threads post 20000 messages each, drained once and in order over a pipe",
             ← concurrent 4 20000) ]

end Tests.Mailbox
