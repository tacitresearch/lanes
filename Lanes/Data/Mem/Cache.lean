/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem

/-!
# A bounded cache in process memory

Values by key, each held `ttl_ms` from when it was put, and at most `capacity` of them: a put
that would hold one more forgets the one put longest ago. A get answers only a value whose time
has not passed, and forgets those whose time has. An erase forgets a key at once, for a value the
application knows has changed.

It is process memory (`Mem`): each instance holds its own, and a restart empties it. So what it
holds is a copy that may be stale for up to `ttl_ms`, and another instance's copy may differ: keep
in it what the application could compute or fetch again, never what it alone knows.

Each operation reads its entries in turn, newest first: it is for a cache of hundreds of entries,
not millions.

Proved (`Lanes/Data/Mem/CacheSound.lean`): it never holds more than `capacity` entries
(`Cache.preserves_bounded`); a get answers only a value one of its entries holds under the key
whose time has not passed (`Cache.get_fresh`); and a get right after a put, within `ttl_ms` of it, answers what it
put (`Cache.get_put`).
-/

@[expose] public section

namespace Lanes.Mem

namespace Cache

/-- How many values a cache holds, and how long each. -/
structure Config where
  capacity : Nat
  ttl_ms : Nat
  deriving DecidableEq, Repr

/-- A value held under its key until `until_ms`. -/
structure Entry (K V : Type) where
  key : K
  value : V
  until_ms : Nat
  deriving DecidableEq, Repr, Hashable

/-- What a cache is asked, at `now_ms`. -/
inductive Op (K V : Type) : Type → Type where
  /-- The value held under `key`, if its time has not passed. -/
  | get (now_ms : Nat) (key : K) : Op K V (Option V)
  /-- Hold `value` under `key` for `ttl_ms`, in place of any held there. -/
  | put (now_ms : Nat) (key : K) (value : V) : Op K V Unit
  /-- Forget the value held under `key`. -/
  | erase (key : K) : Op K V Unit

variable {K V : Type} [BEq K]

/-- The entries whose time has not passed at `now_ms`. -/
def live (now_ms : Nat) (s : List (Entry K V)) : List (Entry K V) := s.filter (now_ms < ·.until_ms)

/-- Answer `op` on the entries `s`, newest first. -/
def step (cfg : Config) {β : Type} (s : List (Entry K V)) : Op K V β → β × List (Entry K V)
  | .get now_ms key => ((live now_ms s |>.find? (·.key == key)).map (·.value), live now_ms s)
  | .put now_ms key value =>
    ((), (⟨key, value, now_ms + cfg.ttl_ms⟩ :: (live now_ms s).filter (!·.key == key)).take cfg.capacity)
  | .erase key => ((), s.filter (!·.key == key))

end Cache

/-- A cache of `cfg` as process memory, empty when its instance starts. -/
def cache (K V : Type) [BEq K] (cfg : Cache.Config) : Mem (Cache.Op K V) (List (Cache.Entry K V)) where
  init := []
  step := Cache.step cfg

/-- **The cache never holds more than `capacity` entries**, in every state it reaches: the proof
`Mem.keep` takes for a cache, here beside it so an application's executable code can give it. -/
theorem Cache.preserves_bounded {K V : Type} [BEq K] {cfg : Cache.Config} :
    (cache K V cfg).Preserves (fun s => s.length ≤ cfg.capacity) where
  init := Nat.zero_le _
  step s op hs := by
    cases op with
    | get now_ms key => exact Nat.le_trans (List.length_filter_le _ _) hs
    | put now_ms key value => exact List.length_take_le _ _
    | erase key => exact Nat.le_trans (List.length_filter_le _ _) hs

end Lanes.Mem
