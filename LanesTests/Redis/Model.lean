/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.Model
import Lanes.Outside.PubSub

/-!
The model of Redis (`Redis.Model`) and of pub/sub (`PubSub`) on runs written by hand: what each
allows, and that each fault it allows, turned off, refuses a run that needs it.
-/

namespace LanesTests.Redis.Model

open Lanes Lanes.Redis

inductive In where
  | reply (call : Nat) (reply : Rpc.Reply Answer)
  | delivered (m : PubSub.Message ByteArray ByteArray)
  | opening
  | gap
  | published (call : Nat) (reply : Rpc.Reply Nat)
  deriving DecidableEq

inductive Out where
  | call (c : Rpc.Call Request)
  | publish (c : Rpc.Call (PubSub.Message ByteArray ByteArray))
  deriving DecidableEq

abbrev sig : Signature where
  Id := Unit
  Msg _ := Unit
  In := In
  Out := Out

def port : Rpc.Port sig Request Answer Unit where
  called | Out.call c => some c | Out.publish _ => none
  replied | In.reply id r => some (id, r) | _ => none

def model (cfg : Model.Config) := Rpc.outside port (Model.server cfg)

def b (s : String) : ByteArray := s.toUTF8

def call (id : Nat) (r : Request) : Lanes.Event sig := .output (Out.call ⟨id, 1000, r⟩)

def ans (id : Nat) (a : Answer) : Lanes.Event sig := .input (In.reply id (.answer a))

def lost (id : Nat) : Lanes.Event sig := .input (In.reply id .unknown)

def exact : Model.Config := { evicts := false, failover := false }

def k := b "k"

def setK (id : Nat) (v : String) (e : Option Expiry := none) : List (Lanes.Event sig) :=
  [call id (.set k (b v) e .always), ans id (.stored true)]

def getK (id : Nat) (v : Option String) : List (Lanes.Event sig) :=
  [call id (.get k), ans id (.value (v.map b))]

def modelTests : List (String × Bool) :=
  [("redis model: a get gives what was set, and nothing else without a fault",
      (model exact).allows (setK 0 "a" ++ getK 1 (some "a"))
        && !(model exact).allows (setK 0 "a" ++ getK 1 (some "b"))
        && !(model exact).allows (setK 0 "a" ++ getK 1 none)),
    ("redis model: overlapping calls take effect in either order, whichever is answered first",
      let setOpen (id : Nat) (v : String) (c : Condition := .always) := call id (.set k (b v) none c)
      (model exact).allows ([setOpen 0 "a", setOpen 1 "b", ans 0 (.stored true), ans 1 (.stored true)]
          ++ getK 2 (some "a"))
        && (model exact).allows [call 0 (.incrBy k 5), call 1 (.incrBy k 2), ans 0 (.count 7),
          ans 1 (.count 2)]
        && (model exact).allows [setOpen 0 "a" .absent, setOpen 1 "b" .absent, ans 0 (.stored false),
          ans 1 (.stored true)]
        && (model exact).allows (setK 0 "a" ++ [call 1 (.del k []), setOpen 2 "c", ans 2 (.stored true),
          ans 1 (.count 1)] ++ getK 3 (some "c"))
        && (model exact).allows (setK 0 "a" ++ [call 1 (.get k), setOpen 2 "b", ans 2 (.stored true),
          ans 1 (.value (some (b "a")))])
        && !(model exact).allows (setK 0 "a" ++ setK 1 "b" ++ getK 2 (some "a"))),
    ("redis model: a pending write that gives a time to live may leave the key gone",
      (model exact).allows (setK 0 "a" ++ [call 1 (.set k (b "b") (some (.ms 10)) .always), lost 1]
          ++ getK 2 none)
        && !(model exact).allows (setK 0 "a" ++ [call 1 (.set k (b "b") none .always), lost 1]
          ++ getK 2 none)),
    ("redis model: a key with a time to live may be gone; with evicts, any key",
      (model exact).allows (setK 0 "a" (some (.ms 10)) ++ getK 1 none)
        && (model { exact with evicts := true }).allows (setK 0 "a" ++ getK 1 none)),
    ("redis model: a write answered unknown may land later, or never",
      (model exact).allows (setK 0 "a" ++ [call 1 (.set k (b "b") none .always), lost 1] ++ getK 2 (some "a")
          ++ getK 3 (some "b") ++ getK 4 (some "b"))
        && (model exact).allows ([call 1 (.set k (b "b") none .always), lost 1] ++ setK 2 "c"
          ++ getK 3 (some "b"))),
    ("redis model: with failover a get may give a value an answered write replaced, without it not",
      (model { exact with failover := true }).allows (setK 0 "a" ++ setK 1 "b" ++ getK 2 (some "a"))
        && !(model exact).allows (setK 0 "a" ++ setK 1 "b" ++ getK 2 (some "a"))),
    ("redis model: INCRBY counts on from what the key may hold",
      (model exact).allows ([call 0 (.incrBy k 5), ans 0 (.count 5), call 1 (.incrBy k 2), ans 1 (.count 7)])
        && !(model exact).allows ([call 0 (.incrBy k 5), ans 0 (.count 5), call 1 (.incrBy k 2), ans 1 (.count 8)])
        && (model exact).allows ([call 0 (.incrBy k 5), lost 0, call 1 (.incrBy k 2), ans 1 (.count 7)])
        && (model exact).allows ([call 0 (.incrBy k 5), lost 0, call 1 (.incrBy k 2), ans 1 (.count 2)])),
    ("redis model: SET NX is stored only if the key may be absent, refused only if it may be there",
      (model exact).allows [call 0 (.set k (b "a") none .absent), ans 0 (.stored true)]
        && !(model exact).allows [call 0 (.set k (b "a") none .absent), ans 0 (.stored false)]
        && !(model exact).allows (setK 0 "a" ++ [call 1 (.set k (b "b") none .absent), ans 1 (.stored true)])),
    ("redis model: DEL counts the keys that may be there, EXPIRE says whether it was",
      (model exact).allows (setK 0 "a" ++ [call 1 (.del k [b "x"]), ans 1 (.count 1)] ++ getK 2 none)
        && !(model exact).allows (setK 0 "a" ++ [call 1 (.del k [b "x"]), ans 1 (.count 2)])
        && !(model exact).allows [call 0 (.expire k (.ms 5)), ans 0 (.applied true)]),
    ("redis model: an error may answer anything and leave its write pending; a reply of the wrong shape never",
      (model exact).allows ([call 0 (.set k (b "a") none .always), ans 0 (.error "OOM")] ++ getK 1 (some "a"))
        && !(model exact).allows [call 0 (.get k), ans 0 .unexpected]
        && !(model exact).allows [call 0 (.get k), ans 0 (.count 1)])]

/-! ## Pub/sub -/

def pubPort : Rpc.Port sig (PubSub.Message ByteArray ByteArray) Nat (PubSub.Event ByteArray ByteArray) where
  called | Out.publish c => some c | Out.call _ => none
  replied | In.published id r => some (id, r) | _ => none
  notified
    | In.delivered m => some (.delivered m)
    | In.opening => some .opening
    | In.gap => some .gap
    | _ => none

def pubsub := Rpc.outside pubPort PubSub.server

def msg (s : String) : PubSub.Message ByteArray ByteArray := ⟨b "c", b s⟩

def pub (id : Nat) (s : String) : Lanes.Event sig := .output (Out.publish ⟨id, 1000, msg s⟩)

def puback (id : Nat) : Lanes.Event sig := .input (In.published id (.answer 1))

def got (s : String) : Lanes.Event sig := .input (In.delivered (msg s))

def opening : Lanes.Event sig := .input In.opening

def gap : Lanes.Event sig := .input In.gap

def pubsubTests : List (String × Bool) :=
  [("pubsub model: a message published is told at most once, and one never published never",
      pubsub.allows [gap, pub 0 "a", puback 0, got "a"]
        && !pubsub.allows [gap, pub 0 "a", puback 0, got "a", got "a"]
        && !pubsub.allows [gap, got "a"]),
    ("pubsub model: a message may be lost",
      pubsub.allows [gap, pub 0 "a", puback 0, pub 1 "b", puback 1, got "b"]),
    ("pubsub model: on a channel, a message is not told after one published after it was answered",
      !pubsub.allows [gap, pub 0 "a", puback 0, pub 1 "b", puback 1, got "b", got "a"]
        && pubsub.allows [gap, pub 0 "a", pub 1 "b", puback 0, puback 1, got "b", got "a"]),
    ("pubsub model: after an opening, a message answered before it is not told; one not yet answered may be",
      !pubsub.allows [opening, gap, pub 0 "a", puback 0, opening, gap, got "a"]
        && pubsub.allows [opening, gap, pub 0 "a", opening, puback 0, gap, got "a"]),
    ("pubsub model: a message answered after the opening and before the gap may be told after the gap",
      pubsub.allows [opening, pub 0 "a", puback 0, gap, got "a"]),
    ("pubsub model: a call id used again does not make an answered message deliverable again",
      !pubsub.allows [opening, gap, pub 0 "a", puback 0, opening, gap, pub 0 "b", got "a"]),
    ("pubsub model: a publish answered with no subscriber was told to none",
      !pubsub.allows [opening, gap, .output (Out.publish ⟨0, 1000, msg "a"⟩),
          .input (In.published 0 (.answer 0)), got "a"])]

def tests : List (String × Bool) := modelTests ++ pubsubTests

end LanesTests.Redis.Model
