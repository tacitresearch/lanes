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
`Rpc.Server`: what each key may hold, and which answers are allowed. It assumes this client
alone writes its keys: a second writer, or a `FLUSHALL`, is outside it.

- A call takes effect at some moment between its call and its answer, so two that overlap take
  effect in either order, whichever is answered first. A call is judged against what its keys
  may have held when it was sent, with any write pending, or answered while it was open, applied
  in any order; and a write answered while another was open may land after it. A write not
  answered, or answered `unknown` or with an error, may take effect at any moment after, or
  never: it may be waiting behind a slow command when its caller gives up.
- A key given a time to live, by a write answered or one still pending, may be gone at any
  moment after: the model has no time. With
  `evicts`, as under `maxmemory` with an `allkeys` policy, so may any key.
- With `failover`, as after a failover under asynchronous replication, or a restart from a
  snapshot or an AOF that lost its last second, a key may hold any value it ever may have held,
  or none: a write answered may be lost.
- `INCRBY` counts on from any decimal the key may hold, zeros in front included, where Redis
  answers those with an error: looser than Redis, never kinder.
- Any command may be answered with an error (`OOM`, `LOADING`, `READONLY`, `BUSY`), after which
  its write may or may not have taken effect. A reply the command does not give is never
  allowed: it is a defect of the client.

`LanesTests/Redis/Model.lean` checks the model on runs written by hand, and the runs recorded from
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

/-- A call open. -/
structure Open where
  call : Nat
  request : Request
  /-- What each key it touches may have held when it was sent. -/
  before : List (ByteArray × List Cell)
  /-- The writes answered while it was open: each may have landed before it, or after. -/
  during : List Request := []

structure State where
  keys : List Key := []
  /-- The writes that may still take effect: open, answered `unknown`, or with an error. -/
  pending : List (Nat × Request) := []
  open_ : List Open := []

def _root_.Lanes.Redis.Request.writes : Request → List ByteArray
  | .set key .. | .incrBy key _ | .expire key _ | .countWindow key .. => [key]
  | .del key more => key :: more
  | .get _ | .mget .. | .publish .. | .ping => []

def _root_.Lanes.Redis.Request.reads : Request → List ByteArray
  | .get key => [key]
  | .mget key more => key :: more
  | .set .. | .incrBy .. | .expire .. | .countWindow .. | .del .. | .publish .. | .ping => []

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

def volatileOf : Request → Bool
  | .set _ _ (some _) _ | .expire .. | .countWindow .. => true
  | .set _ _ none _ | .get _ | .mget .. | .del .. | .incrBy .. | .publish .. | .ping => false

/-- One of `writes` gives `key` a time to live, after which it is gone. -/
private def expiring (writes : List Request) (key : ByteArray) : Bool :=
  writes.any fun r => volatileOf r && (Request.writes r).contains key

variable (cfg : Config)

def State.key (d : State) (key : ByteArray) : Key :=
  (d.keys.find? (·.key == key)).getD { key }

/-- What `key` may hold now. -/
private def State.possible (d : State) (key : ByteArray) : List Cell :=
  let k := d.key key
  let writes := d.pending.map Prod.snd
  let now := closure writes key k.settled
  (now ++ (if cfg.evicts || k.volatile || expiring writes key then [none] else [])
    ++ (if cfg.failover then k.history else [])).eraseDups

def State.setKey (d : State) (k : Key) : State :=
  { d with keys := k :: d.keys.filter (·.key != k.key) }

/-- Every value each key a pending write touches may now hold joins its history. -/
private def State.remember (d : State) : State :=
  let touched := (d.pending.flatMap fun (_, r) => r.writes).eraseDups
  touched.foldl (fun d key =>
    let k := d.key key
    d.setKey { k with history := (k.history ++ d.possible cfg key).eraseDups }) d

/-- What `key` may have held when the call `o` took effect: what it held when `o` was sent,
with any write pending or answered while `o` was open applied, or what it may hold now. -/
private def State.seen (d : State) (o : Open) (key : ByteArray) : List Cell :=
  let rest : State := { d with pending := d.pending.filter (·.1 != o.call) }
  let others := rest.pending.map Prod.snd ++ o.during
  (closure others key ((o.before.lookup key).getD [none]) ++ rest.possible cfg key
    ++ (if expiring others key then [none] else [])).eraseDups

/-- The write `call` landed, leaving `after` under each key it writes. -/
def State.settle (d : State) (call : Nat) (r : Request) (after : ByteArray → List Cell) : State :=
  let d := { d with pending := d.pending.filter (·.1 != call) }
  r.writes.foldl (fun d key =>
    let k := d.key key
    d.setKey { k with settled := after key, history := (k.history ++ after key).eraseDups
                      volatile := k.volatile || volatileOf r }) d

/-- Whether `vs`, answered to a read of `keys`, are values the keys may have held. -/
def mayRead (seen : ByteArray → List Cell) (keys : List ByteArray) (vs : List Cell) : Bool :=
  keys.length == vs.length && (keys.zip vs).all fun (key, v) => (seen key).contains v

/-- What the model is after `r` lands answered `a`, on a key that may have held what `seen`
gives, and with the writes `during` able to land after it. -/
def State.landed (d : State) (call : Nat) (r : Request) (seen : ByteArray → List Cell)
    (during : List Request) : Answer → Option State
  | .error _ => some d
  | .unexpected => none
  | .value v =>
    match r with
    | .get key => if mayRead seen [key] [v] then some d else none
    | _ => none
  | .values vs =>
    match r with
    | .mget key more =>
      if mayRead seen (key :: more) vs then some d else none
    | _ => none
  | .stored done =>
    match r with
    | .set key value _ condition =>
      let before := (seen key).filter (condition.holds · == done)
      if before.isEmpty then none
      else some (d.settle call r fun k => closure during k (if done then [some value] else before))
    | _ => none
  | .count n =>
    match r with
    | .del key more =>
      let keys := (key :: more).eraseDups
      let surely := keys.countP fun k => (seen k).all Option.isSome
      let maybe := keys.countP fun k => (seen k).any Option.isSome
      if surely ≤ n ∧ n ≤ maybe then some (d.settle call r fun k => closure during k [none]) else none
    | .incrBy key by_ =>
      if (seen key).any (intOf · == some (n - by_)) then
        some (d.settle call r fun k => closure during k [cellOf n]) else none
    | .countWindow key .. =>
      if (seen key).any (intOf · == some (n - 1)) then
        some (d.settle call r fun k => closure during k [cellOf n]) else none
    | .publish .. => if 0 ≤ n then some d else none
    | _ => none
  | .applied done =>
    match r with
    | .expire key _ =>
      if (seen key).any (·.isSome == done) then
        some (d.settle call r fun k => closure during k ((seen k).filter (·.isSome == done))) else none
    | _ => none
  | .pong =>
    match r with
    | .ping => some d
    | _ => none

/-- What the model is after the call `o` is answered `a`, if Redis may answer so. A write
answered with an error may still land, so it stays pending. -/
@[no_expose] def State.reply (d : State) (o : Open) (a : Answer) : Option State :=
  let seen := d.seen cfg o
  let others := { d with pending := d.pending.filter (·.1 != o.call) }
  others.landed o.call o.request seen o.during a |>.map fun d' =>
    { d' with pending := d'.pending.filter (·.1 != o.call)
        ++ (if a matches .error _ then d.pending.filter (·.1 == o.call) else []) }

@[no_expose] def server : Rpc.Server State Request Answer Unit where
  init := {}
  receive d call :=
    let r := call.request
    let keys := (r.writes ++ r.reads).eraseDups
    let d := { d with open_ := ⟨call.id, r, keys.map fun k => (k, d.possible cfg k), []⟩ :: d.open_
                      pending := if r.writes.isEmpty then d.pending else (call.id, r) :: d.pending }
    d.remember cfg
  answer d call a := do
    let o ← d.open_.find? (·.call == call)
    let d' ← d.reply cfg o a
    let rest := d'.open_.filter (·.call != call)
    let landed := !o.request.writes.isEmpty && !(a matches .error _)
    let open_ := if landed then rest.map fun o' => { o' with during := o.request :: o'.during } else rest
    some (({ d' with open_ } : State).remember cfg)

end Lanes.Redis.Model
