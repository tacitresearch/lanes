/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Client
public import Lanes.Services.Redis.Subscriber

/-!
The IO of a subscriber to Redis's pub/sub: a connection of its own, outside the pool, opened
again whenever it closes, and the subscriber (`Redis.Subscriber.step`) told what happened and
obeyed, deciding nothing here (rule 3.9). What it hands on goes to `deliver`, on the task that
reads the connection.
-/

public section

namespace Lanes.Redis.Subscriber

open Std Std.Async

inductive Delivery where
  | gap
  | message (m : Message)

/-- Run the subscriber for good: connect, subscribe, read, and connect again after it closes. -/
partial def run (client : Client.Config) (cfg : Config) (deliver : Delivery → BaseIO Unit) :
    Async Unit := do
  let state ← IO.mkRef ({} : State)
  let restart ← IO.mkRef false
  let tell (e : Event) : BaseIO (List Action) :=
    state.modifyGet fun s => let (s, actions) := step cfg s e; (actions, s)
  let rec loop : Async Unit := do
    let pending ← IO.mkRef ([] : List (List Value))
    let session ← connect client fun items => pending.modify (· ++ [items])
    let mut delay_ms := 0
    if let some s := session then
      restart.set false
      let perform (actions : List Action) : Async Unit := do
        for a in actions do
          match a with
          | .subscribe command => s.subscribe command
          | .gap => deliver .gap
          | .message m => deliver (.message m)
          | .restart => restart.set true
          | .reconnect _ => pure ()
      perform (← tell .opened)
      repeat
        for items in ← pending.modifyGet fun ps => (ps, []) do
          perform (← tell (.pushed items))
        if (← s.closed) || (← restart.get) then break
        s.tell (Conn.receivedEvent (← observing s.receive))
      s.close
    for a in ← tell .closed do
      if let .reconnect ms := a then delay_ms := ms
    Std.Async.sleep (.ofNat delay_ms)
    loop
  loop

end Lanes.Redis.Subscriber
