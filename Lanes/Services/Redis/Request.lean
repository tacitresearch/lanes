/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.Resp

/-!
# Typed commands and their answers

The commands an application sends (`Request`), their bytes (`Request.command`), and what a
reply to each means (`Request.answer`), naming every shape of reply. A reply of a shape the
command does not give is `unexpected`, and an error reply is `error` with its text.

`countWindow` counts a key up and gives it a time to live when it was not there, in one Lua
script, so that no key is left without one: the counter of a fixed window, for rate limits.
-/

@[expose] public section

namespace Lanes.Redis

inductive Expiry where
  | seconds (n : Nat) (positive : 0 < n := by omega)
  | ms (n : Nat) (positive : 0 < n := by omega)
  deriving DecidableEq, Repr

inductive Condition where
  | always
  /-- `NX`: only when the key is not there. -/
  | absent
  /-- `XX`: only when the key is there. -/
  | present
  deriving DecidableEq, Repr

inductive Request where
  | get (key : ByteArray)
  | set (key value : ByteArray) (expiry : Option Expiry) (condition : Condition)
  | del (key : ByteArray) (more : List ByteArray)
  | incrBy (key : ByteArray) (by_ : Int)
  | expire (key : ByteArray) (expiry : Expiry)
  | mget (key : ByteArray) (more : List ByteArray)
  | publish (channel message : ByteArray)
  /-- A window of no time would delete the key at each count, which would then never limit. -/
  | countWindow (key : ByteArray) (window_ms : Nat) (positive : 0 < window_ms)
  | ping
  deriving DecidableEq

inductive Answer where
  | value (v : Option ByteArray)
  | values (vs : List (Option ByteArray))
  /-- A `SET`: false when its condition did not hold and nothing was set. -/
  | stored (done : Bool)
  /-- Keys deleted, the counter's value, or subscribers a message reached. -/
  | count (n : Int)
  /-- An `EXPIRE`: false when the key was not there. -/
  | applied (done : Bool)
  | pong
  | error (message : String)
  | unexpected
  deriving DecidableEq

private def text (s : String) : ByteArray := s.toUTF8

private def windowScript : String :=
  "local n = redis.call('INCR', KEYS[1]) if n == 1 then redis.call('PEXPIRE', KEYS[1], ARGV[1]) end return n"

private def Expiry.args : Expiry → Command
  | .seconds n _ => [text "EX", text (toString n)]
  | .ms n _ => [text "PX", text (toString n)]

private def Condition.args : Condition → Command
  | .always => []
  | .absent => [text "NX"]
  | .present => [text "XX"]

@[no_expose] def Request.command : Request → Command
  | .get key => [text "GET", key]
  | .set key value expiry condition =>
    [text "SET", key, value] ++ (expiry.map Expiry.args).getD [] ++ condition.args
  | .del key more => text "DEL" :: key :: more
  | .incrBy key by_ => [text "INCRBY", key, text (toString by_)]
  | .expire key (.seconds n _) => [text "EXPIRE", key, text (toString n)]
  | .expire key (.ms n _) => [text "PEXPIRE", key, text (toString n)]
  | .mget key more => text "MGET" :: key :: more
  | .publish channel message => [text "PUBLISH", channel, message]
  | .countWindow key window_ms _ =>
    [text "EVAL", text windowScript, text "1", key, text (toString window_ms)]
  | .ping => [text "PING"]

/-- A bulk string or a null. -/
private def Value.bulk? : Value → Option (Option ByteArray)
  | .bulk b => some (some b)
  | .null => some none
  | .simple _ | .error _ | .int _ | .array _ | .double _ | .bool _ | .bigNumber _
  | .verbatim _ _ | .map _ | .set _ | .push _ => none

private def Value.int? : Value → Option Int
  | .int n => some n
  | .simple _ | .error _ | .bulk _ | .null | .array _ | .double _ | .bool _ | .bigNumber _
  | .verbatim _ _ | .map _ | .set _ | .push _ => none

private def Value.bulks? : Value → Option (List (Option ByteArray))
  | .array xs => xs.mapM Value.bulk?
  | .simple _ | .error _ | .int _ | .bulk _ | .null | .double _ | .bool _ | .bigNumber _
  | .verbatim _ _ | .map _ | .set _ | .push _ => none

/-- `+OK`, or the null of a `SET` whose condition did not hold. -/
private def Value.stored? : Value → Option Bool
  | .simple "OK" => some true
  | .null => some false
  | .simple _ | .error _ | .int _ | .bulk _ | .array _ | .double _ | .bool _ | .bigNumber _
  | .verbatim _ _ | .map _ | .set _ | .push _ => none

private def Value.pong? : Value → Bool
  | .simple "PONG" => true
  | .simple _ | .error _ | .int _ | .bulk _ | .null | .array _ | .double _ | .bool _
  | .bigNumber _ | .verbatim _ _ | .map _ | .set _ | .push _ => false

private def Value.error? : Value → Option String
  | .error s => some s
  | .simple _ | .int _ | .bulk _ | .null | .array _ | .double _ | .bool _ | .bigNumber _
  | .verbatim _ _ | .map _ | .set _ | .push _ => none

private def orUnexpected : Option Answer → Answer
  | some a => a
  | none => .unexpected

/-- What `v`, the reply to `r`, means. -/
@[no_expose] def Request.answer (r : Request) (v : Value) : Answer :=
  match v.error? with
  | some e => .error e
  | none =>
    match r with
    | .get _ => orUnexpected (v.bulk?.map .value)
    | .mget _ more =>
      orUnexpected ((v.bulks?.filter (·.length == more.length + 1)).map .values)
    | .set .. => orUnexpected (v.stored?.map .stored)
    | .del .. | .incrBy .. | .publish .. | .countWindow .. => orUnexpected (v.int?.map .count)
    | .expire .. =>
      match v.int? with
      | some 1 => .applied true
      | some 0 => .applied false
      | some _ | none => .unexpected
    | .ping => if v.pong? then .pong else .unexpected

end Lanes.Redis
