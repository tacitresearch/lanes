/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Rpc
public import Lanes.Services.Redis.Request

/-!
# What Redis may answer

A model of Redis or Valkey as the client's commands see it (`Redis.Request`), as an
`Rpc.Server`: what each key may hold, and which answers are allowed.

- A write takes effect at some moment between its call and its answer. One not answered, or
  answered `unknown` or with an error, may take effect at any moment after, or never; it may be
  waiting behind a slow command when its caller gives up. So what a key may hold is what the
  last answered write left, with any of the writes still pending applied after it, in any order.
- A key given a time to live may be gone at any moment after: the model has no time. With
  `evicts`, as under `maxmemory` with an `allkeys` policy, so may any key.
- With `failover`, as after a failover under asynchronous replication, or a restart from a
  snapshot or an AOF that lost its last second, a key may hold any value it ever may have held,
  or none: a write answered may be lost.
- Any command may be answered with an error (`OOM`, `LOADING`, `READONLY`, `BUSY`), after which
  its write may or may not have taken effect. A reply the command does not give is never
  allowed: it is a defect of the client.

`Tests/Redis/Model.lean` checks the model on runs written by hand, and the runs recorded from
`redis-server` (`oracles/redis`) against it.
-/

@[expose] public section

namespace Lanes.Redis.Model

structure Config where
  /-- Any key may be evicted at any moment. -/
  evicts : Bool := true
  /-- A key may hold any value it ever may have held: answered writes may be lost. -/
  failover : Bool := true

abbrev Cell := Option ByteArray

structure Key where
  key : ByteArray
  /-- What it may hold after the last write to it was answered. -/
  settled : List Cell := [none]
  /-- Every value it may have held. -/
  history : List Cell := [none]
  /-- It was given a time to live. -/
  volatile : Bool := false
  deriving DecidableEq

structure State where
  keys : List Key := []
  /-- The writes that may still take effect: open, answered `unknown`, or with an error. -/
  pending : List (Nat × Request) := []
  /-- The calls open. -/
  open_ : List (Nat × Request) := []

def _root_.Lanes.Redis.Request.writes : Request → List ByteArray
  | .set key .. | .incrBy key _ | .expire key _ | .countWindow key .. => [key]
  | .del key more => key :: more
  | .get _ | .mget .. | .publish .. | .ping => []

def intOf : Cell → Option Int
  | none => some 0
  | some b => readInt? b.data.toList

def cellOf (n : Int) : Cell := some (toString n).toUTF8

def _root_.Lanes.Redis.Condition.holds : Condition → Cell → Bool
  | .always, _ => true
  | .absent, c => c.isNone
  | .present, c => c.isSome

/-- What `r` may leave under `key` if it lands on `c`. -/
def effects (r : Request) (key : ByteArray) (c : Cell) : List Cell :=
  if !(Request.writes r).contains key then [c] else
  match r with
  | .set _ value _ condition => [if condition.holds c then some value else c]
  | .del .. => [none]
  | .incrBy _ by_ => [((intOf c).map (cellOf ∘ (· + by_))).getD c]
  | .countWindow .. => [((intOf c).map (cellOf ∘ (· + 1))).getD c]
  | .expire .. | .get _ | .mget .. | .publish .. | .ping => [c]

/-- `start` with any of `writes` applied after it, in any order, each once or more. -/
def closure (writes : List Request) (key : ByteArray) (start : List Cell) : List Cell :=
  (List.range writes.length).foldl
    (fun acc _ => (acc ++ acc.flatMap fun c => writes.flatMap (effects · key c)).eraseDups) start

variable (cfg : Config)

def State.key (d : State) (key : ByteArray) : Key :=
  (d.keys.find? (·.key == key)).getD { key }

/-- What `key` may hold now. -/
def State.possible (d : State) (key : ByteArray) : List Cell :=
  let k := d.key key
  let now := closure (d.pending.map (·.2)) key k.settled
  (now ++ (if cfg.evicts || k.volatile then [none] else [])
    ++ (if cfg.failover then k.history else [])).eraseDups

def State.setKey (d : State) (k : Key) : State :=
  { d with keys := k :: d.keys.filter (·.key != k.key) }

/-- Every value each key a pending write touches may now hold joins its history. -/
def State.remember (d : State) : State :=
  let touched := (d.pending.flatMap fun (_, r) => r.writes).eraseDups
  touched.foldl (fun d key =>
    let k := d.key key
    d.setKey { k with history := (k.history ++ d.possible cfg key).eraseDups }) d

def volatileOf : Request → Bool
  | .set _ _ (some _) _ | .expire .. | .countWindow .. => true
  | .set _ _ none _ | .get _ | .mget .. | .del .. | .incrBy .. | .publish .. | .ping => false

/-- The write `call` landed, leaving `after` under each key it writes. -/
def State.settle (d : State) (call : Nat) (r : Request) (after : ByteArray → List Cell) : State :=
  let d := { d with pending := d.pending.filter (·.1 != call) }
  r.writes.foldl (fun d key =>
    let k := d.key key
    d.setKey { k with settled := after key, history := (k.history ++ after key).eraseDups
                      volatile := k.volatile || volatileOf r }) d

/-- Whether `vs`, answered to a read of `keys`, are values the keys may hold. -/
def State.mayRead (d : State) (keys : List ByteArray) (vs : List Cell) : Bool :=
  keys.length == vs.length && (keys.zip vs).all fun (key, v) => (d.possible cfg key).contains v

/-- What the model is after `r` lands answered `a`, judged with the other writes pending. -/
def State.landed (d : State) (call : Nat) (r : Request) : Answer → Option State
  | .error _ => some d
  | .unexpected => none
  | .value v =>
    match r with
    | .get key => if d.mayRead cfg [key] [v] then some d else none
    | _ => none
  | .values vs =>
    match r with
    | .mget key more =>
      if d.mayRead cfg (key :: more) vs then some d else none
    | _ => none
  | .stored done =>
    match r with
    | .set key value _ condition =>
      let before := (d.possible cfg key).filter (condition.holds · == done)
      if before.isEmpty then none
      else some (d.settle call r fun _ => if done then [some value] else before)
    | _ => none
  | .count n =>
    match r with
    | .del key more =>
      let keys := (key :: more).eraseDups
      let surely := keys.countP fun k => (d.possible cfg k).all Option.isSome
      let maybe := keys.countP fun k => (d.possible cfg k).any Option.isSome
      if surely ≤ n ∧ n ≤ maybe then some (d.settle call r fun _ => [none]) else none
    | .incrBy key by_ =>
      if (d.possible cfg key).any (intOf · == some (n - by_)) then
        some (d.settle call r fun _ => [cellOf n]) else none
    | .countWindow key .. =>
      if (d.possible cfg key).any (intOf · == some (n - 1)) then
        some (d.settle call r fun _ => [cellOf n]) else none
    | .publish .. => if 0 ≤ n then some d else none
    | _ => none
  | .applied done =>
    match r with
    | .expire key _ =>
      if (d.possible cfg key).any (·.isSome == done) then
        some (d.settle call r fun k => (d.possible cfg k).filter (·.isSome == done)) else none
    | _ => none
  | .pong =>
    match r with
    | .ping => some d
    | _ => none

/-- What the model is after `r` is answered `a`, if Redis may answer so. -/
def State.reply (d : State) (call : Nat) (r : Request) (a : Answer) : Option State :=
  let others := { d with pending := d.pending.filter (·.1 != call) }
  others.landed cfg call r a |>.map fun d' => { d' with pending := d'.pending.filter (·.1 != call)
    ++ (if a matches .error _ then d.pending.filter (·.1 == call) else []) }

def server : Rpc.Server State Request Answer Unit where
  init := {}
  receive d call :=
    let d := { d with open_ := (call.id, call.request) :: d.open_
                      pending := if call.request.writes.isEmpty then d.pending
                        else (call.id, call.request) :: d.pending }
    d.remember cfg
  answer d call a := do
    let (_, r) ← d.open_.find? (·.1 == call)
    let d' ← d.reply cfg call r a
    some (({ d' with open_ := d'.open_.filter (·.1 != call) } : State).remember cfg)

end Lanes.Redis.Model
