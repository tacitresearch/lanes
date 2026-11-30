/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Mailbox

/-!
A mailbox between threads: a `Mailbox.Box` in a reference any thread posts to and one thread
drains, and the wake a post owes (`Mailbox.post`). It performs what `Mailbox.post` and
`Mailbox.drain` decide.
-/

public section

namespace Lanes

/-- A mailbox one thread drains. `wake` tells that thread there is something to drain: a write
to a pipe its loop waits for. -/
structure Mailbox (α : Type) where
  private mk ::
  bounds : Mailbox.Bounds
  private box : IO.Ref (Mailbox.Box α)
  private wake : BaseIO Unit

namespace Mailbox

variable {α : Type}

def new (bounds : Bounds) (wake : BaseIO Unit) : BaseIO (Mailbox α) :=
  return { bounds, box := ← IO.mkRef {}, wake }

/-- Post `x`, and wake the drainer if the box was empty. -/
def send (mb : Mailbox α) (kind : Kind) (x : α) : BaseIO Posted := do
  let posted ← mb.box.modifyGet fun box =>
    match Mailbox.post mb.bounds kind x box with
    | (posted, box) => (posted, box)
  if posted == .taken true then mb.wake
  return posted

/-- What was posted, oldest first. The drainer reads its wakes before it drains, so that a post
after the drain wakes it again. -/
def take (mb : Mailbox α) : BaseIO (List α) :=
  mb.box.modifyGet fun box =>
    match Mailbox.drain box with
    | (posts, box) => (posts, box)

end Mailbox

end Lanes
