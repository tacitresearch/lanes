/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Db.Columns
public import Lanes.Db.Txn

/-!
# Leases and semaphores: slots of a key held in rows, with fencing tokens and a queue of waiters
-/

@[expose] public section

namespace Lanes.Db.Leases

lanes_data structure Hold where
  key : String
  slot : Int64
  token : Int64
  holder : String
  expires_ms : Int64
  deriving DecidableEq, Repr, Hashable
  table holds "lanes_holds" key key, slot

lanes_data structure Wait where
  key : String
  ticket : Int64
  holder : String
  expires_ms : Int64
  deriving DecidableEq, Repr, Hashable
  table waits "lanes_waits" key key, ticket

lanes_data structure Counter where
  key : String
  /-- The last token, or ticket, given under the key. -/
  last : Int64
  /-- Every ticket up to this one has been granted or has left the queue. -/
  served : Int64
  deriving DecidableEq, Repr, Hashable
  table counters "lanes_tokens" key key

def tables : Schema := [holds.table, waits.table, counters.table]

lanes_data structure Grant where
  key : String
  slot : Int64
  token : Int64
  deriving DecidableEq, Repr, Hashable, Sample

def Hold.grant (h : Hold) : Grant := ⟨h.key, h.slot, h.token⟩

structure Config where
  /-- The most slots of a key; an acquire of more aborts. -/
  holders_max : Nat := 64
  /-- The most tickets of a key out at once; a queue at it answers `full`. -/
  waiters_max : Nat := 64
  /-- A hold or a wait asked for a time outside these aborts. -/
  ttl_min_ms : Nat := 100
  ttl_max_ms : Nat := 86400000
  deriving Repr

lanes_data inductive Mode where
  /-- Answer `full` when no slot is free. -/
  | now
  /-- Take a ticket when no slot is free. -/
  | queue
  /-- Ask again under a ticket. -/
  | poll (ticket : Int64)
  deriving DecidableEq, Repr, Hashable, Sample

inductive Acquired where
  | granted (g : Grant)
  /-- The holder held a slot of the key already: its hold is extended. -/
  | held (g : Grant)
  | waiting (ticket : Int64)
  | full
  /-- The ticket is no longer in the queue. -/
  | lost
  deriving DecidableEq, Repr, Hashable

namespace Config

variable (cfg : Config)

def admits (n ttl_ms : Nat) : Bool :=
  0 < n && n ≤ cfg.holders_max && cfg.ttl_min_ms ≤ ttl_ms && ttl_ms ≤ cfg.ttl_max_ms

end Config

/-- The live hold of `holder` among a key's slots. -/
def own (holder : String) (now_ms : Int64) (slots : List (Int64 × Option Hold)) : Option Hold :=
  slots.findSome? fun (_, o) => o.filter fun h => h.holder == holder && decide (now_ms < h.expires_ms)

/-- The first slot with no hold live at `now_ms`. -/
def free (now_ms : Int64) (slots : List (Int64 × Option Hold)) : Option Int64 :=
  (slots.find? fun (_, o) => o.all fun h => decide (h.expires_ms ≤ now_ms)).map (·.1)

def counter (key : String) : Txn Counter := do
  return (← counters.get [.text key]).getD { key, last := 0, served := 0 }

def slotsOf (key : String) (n : Nat) : Txn (List (Int64 × Option Hold)) :=
  (List.range n).mapM fun i => do
    return (Int64.ofNat i, ← holds.get [.text key, .int (Int64.ofNat i)])

/-- Move past each ticket up to `upto` whose waiter is gone or expired at `now_ms`, deleting the
expired ones, and stop at a live one. -/
def skip (key : String) (upto now_ms : Int64) : Nat → Int64 → Txn Int64
  | 0, s => pure s
  | fuel + 1, s =>
    if s < upto then do
      match ← waits.get [.text key, .int (s + 1)] with
      | some w =>
        if now_ms < w.expires_ms then pure s
        else do
          let _ ← waits.delete [.text key, .int (s + 1)]
          skip key upto now_ms fuel (s + 1)
      | none => skip key upto now_ms fuel (s + 1)
    else pure s

def grantAt (key holder : String) (slot token expires_ms : Int64) (c : Counter) : Txn Acquired := do
  let _ ← holds.upsert { key, slot, token, holder, expires_ms }
  let _ ← counters.upsert { c with served := token }
  return .granted ⟨key, slot, token⟩

/-- A slot for `holder` if one is free and no live waiter is ahead of it, else a ticket in mode
`queue`. -/
def take (cfg : Config) (key holder : String) (expires_ms now_ms : Int64) (queue : Bool)
    (c : Counter) (slots : List (Int64 × Option Hold)) : Txn Acquired := do
  let s ← skip key c.last now_ms cfg.waiters_max c.served
  match (if s = c.last then free now_ms slots else none) with
  | some slot => grantAt key holder slot (c.last + 1) expires_ms { c with last := c.last + 1 }
  | none =>
    if queue && (c.last - s).toInt < cfg.waiters_max then
      let _ ← waits.insert { key, ticket := c.last + 1, holder, expires_ms }
      let _ ← counters.upsert { key, last := c.last + 1, served := s }
      return .waiting (c.last + 1)
    else
      let _ ← counters.upsert { c with served := s }
      return .full

/-- The turn of `ticket`: a slot if every ticket before it is gone and one is free. -/
def turn (cfg : Config) (key holder : String) (ticket expires_ms now_ms : Int64) (c : Counter)
    (slots : List (Int64 × Option Hold)) : Txn Acquired := do
  match ← waits.get [.text key, .int ticket] with
  | some w =>
    if w.holder = holder ∧ c.served < ticket ∧ ticket ≤ c.last then
      let s ← skip key (ticket - 1) now_ms cfg.waiters_max c.served
      match (if s = ticket - 1 then free now_ms slots else none) with
      | some slot =>
        let _ ← waits.delete [.text key, .int ticket]
        grantAt key holder slot ticket expires_ms c
      | none =>
        let _ ← waits.update { w with expires_ms }
        let _ ← counters.upsert { c with served := s }
        return .waiting ticket
    else return .lost
  | none => return .lost

/-- Take one of the `n` slots of `key` for `ttl_ms`, as `mode` says. -/
def acquire (cfg : Config) (key holder : String) (n ttl_ms : Nat) (now_ms : Int64) (mode : Mode) :
    Txn Acquired := do
  if !cfg.admits n ttl_ms then Txn.abort s!"an acquire of {n} slots for {ttl_ms} ms is outside the bounds"
  let c ← counter key
  if c.last = Int64.maxValue then Txn.abort s!"the tokens of {key} are spent"
  let slots ← slotsOf key n
  let expires_ms := now_ms + Int64.ofNat ttl_ms
  match own holder now_ms slots with
  | some h =>
    let _ ← holds.update { h with expires_ms }
    return .held h.grant
  | none =>
    match mode with
    | .now => take cfg key holder expires_ms now_ms false c slots
    | .queue => take cfg key holder expires_ms now_ms true c slots
    | .poll ticket => turn cfg key holder ticket expires_ms now_ms c slots

/-- The hold of a grant, if it is still the grant's and live at `now_ms`. -/
def current (g : Grant) (now_ms : Int64) : Txn (Option Hold) := do
  return (← holds.get [.text g.key, .int g.slot]).filter fun h =>
    h.token == g.token && decide (now_ms < h.expires_ms)

/-- Extend a hold that is still the grant's: whether it was. -/
def renew (cfg : Config) (g : Grant) (ttl_ms : Nat) (now_ms : Int64) : Txn Bool := do
  if !(cfg.ttl_min_ms ≤ ttl_ms && ttl_ms ≤ cfg.ttl_max_ms) then
    Txn.abort s!"a renewal for {ttl_ms} ms is outside the bounds"
  match ← current g now_ms with
  | some h => holds.update { h with expires_ms := now_ms + Int64.ofNat ttl_ms }
  | none => return false

/-- Give back the grant's slot, if it is still the grant's: whether it was. -/
def release (g : Grant) : Txn Bool := do
  match ← holds.get [.text g.key, .int g.slot] with
  | some h => if h.token = g.token then holds.delete [.text g.key, .int g.slot] else return false
  | none => return false

/-- Run `body` only while the grant is current: `none`, and nothing, for a stale token. -/
def fenced {α : Type} (g : Grant) (now_ms : Int64) (body : Txn α) : Txn (Option α) := do
  match ← current g now_ms with
  | some _ => some <$> body
  | none => return none

/-! ## The requests, as a handler -/

lanes_data inductive Req where
  | acquire (key holder : String) (ttl_ms : Nat) (mode : Mode)
  | renew (grant : Grant) (ttl_ms : Nat)
  | release (grant : Grant)
  deriving DecidableEq, Repr, Hashable, Sample

inductive Ans where
  | acquired (a : Acquired)
  | renewed (ok : Bool)
  | released (ok : Bool)
  deriving DecidableEq, Repr, Hashable

/-- The requests on keys of `slots key` slots each. -/
def handler (cfg : Config) (slots : String → Nat) : Handler Req Ans where
  txnAt c
    | .acquire key holder ttl_ms mode =>
      .acquired <$> acquire cfg key holder (slots key) ttl_ms (Int64.ofNat c.now_ms) mode
    | .renew g ttl_ms => .renewed <$> renew cfg g ttl_ms (Int64.ofNat c.now_ms)
    | .release g => .released <$> release g

end Lanes.Db.Leases
