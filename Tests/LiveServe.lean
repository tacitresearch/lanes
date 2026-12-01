/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Live routes served over HTTP on the store in memory: a live route's token, version and `lanes-rewatch`, the stream that tells a write to what a route read, the stream refused past its bounds or with a token not signed, the client's script, and a program with live routes refused without a key. -/

namespace Tests.LiveServe

open Lanes Lanes.Db Lanes.Http Std.Async

def notes : TableOf (Int64 × String) where
  table := { name := "lanes_live_notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

inductive Req where
  | write (id : Int64) (body : String)
  | read (id : Int64)
  deriving DecidableEq

def readQ (id : Int64) : Query (Option (Int64 × String)) := notes.query.get [.int id]

def handler : Handler Req (Option (Int64 × String)) where
  txn
    | .write id body => do discard <| notes.upsert (id, body); return none
    | .read id => (readQ id).txn

def program : Program Req (Option (Int64 × String)) :=
  { schema := [notes.table], handler
    queries := fun | .read id => some ⟨readQ id, fun _ => rfl⟩ | .write .. => none
    live := fun | .read _ => true | .write .. => false
    liveTables := ["lanes_live_notes"] }

def bridge : Bridge (Relay.sig Req (Option (Int64 × String))) where
  decode id request :=
    match request.path with
    | ["notes", n] => match n.toInt? with
      | some i => .ok (.request id (.read (Int64.ofInt i)))
      | none => .error (.text "not found\n" 404)
    | ["write", n, body] => match n.toInt? with
      | some i => .ok (.request id (.write (Int64.ofInt i) body))
      | none => .error (.text "not found\n" 404)
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id a => some (id, .text s!"{a.map (·.2)}")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

def key : ByteArray := "a key of the tests, thirty-two bytes".toUTF8

def get (port : UInt16) (path : List String) (headers : List (String × String) := []) : IO Response :=
  Client.fetch port { method := .get, path, headers }

def stream (port : UInt16) (tokens : List String) (enough : List Sse.Event → Bool)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) (timeout_ms : Nat := 5000) : IO (List Sse.Event) :=
  Client.events port { method := .get, path := Live.streamPath, query := tokens.map ("w", ·) } enough
    (timeout_ms := timeout_ms) (onEvent := onEvent)

def named (name : String) (es : List Sse.Event) : List String :=
  (es.filter (·.event == some name)).map (·.data)

/-- The tests on `store`, named after `label`, once `settle_ms` has let the first tick come. -/
def serving {S : Type} [WebStore S] (label : String) (store : S) (settle_ms : Nat) : IO (List (String × Bool)) := do
  let .ok started ← (Http.start store program).block | return [(s!"{label}: the program starts", false)]
  let noKey ← (Http.serve (.store started bridge) { port := 0 }).toBaseIO
  let running ← Http.serve (.store started bridge { live := { keys := [key], recheck_ms := 600000 } })
    { port := 0, poll_ms := 20 }
  let some port := running.port | return [(s!"{label}: the server listens", false)]
  -- The first tick after the start resyncs every watch, as after any loss.
  IO.sleep settle_ms.toUInt32
  discard <| get port ["write", "1", "a"]
  let first ← get port ["notes", "1"]
  let token := (first.header? Live.tokenHeader).getD ""
  let again ← get port ["notes", "1"] [(Live.watchingHeader, token)]
  let other ← get port ["notes", "2"] [(Live.watchingHeader, token)]
  let wrote ← IO.mkRef false
  let told ← stream port [token] (fun es => !(named "changed" es).isEmpty) fun e => do
    if e.event == some "watching" && !(← wrote.get) then
      wrote.set true
      discard <| get port ["write", "1", "b"]
  let fresh := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let untouched ← stream port [fresh] (fun _ => false) (timeout_ms := 500) fun e => do
    if e.event == some "watching" then discard <| get port ["write", "9", "z"]
  let forged ← stream port ["x" ++ token] (fun es => !(named "denied" es).isEmpty)
  let many ← stream port (List.replicate (Live.watches_max + 1) token) (fun es => !(named "denied" es).isEmpty)
  let script ← get port Live.scriptPath
  running.stop.block
  let rechecking ← Http.serve (.store started bridge { live := { keys := [key], recheck_ms := 200 } })
    { port := 0, poll_ms := 20 }
  let some port := rechecking.port | return [(s!"{label}: the server listens", false)]
  IO.sleep settle_ms.toUInt32
  let quiet := ((← get port ["notes", "1"]).header? Live.tokenHeader).getD ""
  let rechecked ← stream port [quiet] (fun es => !(named "changed" es).isEmpty)
  rechecking.stop.block
  return [
    (s!"{label}: a program with live routes and no key is refused at start",
      match noKey with | .error e => (toString e).startsWith "live routes need a key" | .ok _ => false),
    (s!"{label}: a live route answers with its version, its token, and lanes-rewatch 1 when unwatched",
      first.status == 200 && ((first.header? "lanes-version").bind Live.version?).isSome
        && !token.isEmpty && first.header? Live.rewatchHeader == some "1"),
    (s!"{label}: fetched again under a token that covers what it read, lanes-rewatch is 0",
      again.header? Live.rewatchHeader == some "0"),
    (s!"{label}: a route the token does not name is watched again",
      other.header? Live.rewatchHeader == some "1"),
    (s!"{label}: the stream opens, and a write to what a route read is told as its index",
      named "watching" told == ["1"] && named "changed" told == ["0"]),
    (s!"{label}: a write to a row a route did not read is not told",
      named "watching" untouched == ["1"] && named "changed" untouched == []),
    (s!"{label}: a watch nothing wrote to is told by a re-check, within recheck_ms",
      named "changed" rechecked == ["0"]),
    (s!"{label}: a token the server's key did not sign is denied",
      named "denied" forged == ["a token does not verify"]),
    (s!"{label}: a stream naming more than watches_max routes is denied, not cut short",
      (named "denied" many).length == 1 && (named "watching" many).isEmpty),
    (s!"{label}: the client's script is served",
      script.status == 200 && script.header? "content-type" == some "text/javascript"
        && ((String.fromUTF8? script.body).getD "").startsWith "// The client of live routes")]

def live : IO (List (String × Bool)) := do
  serving "live serve" (← Memory.Database.new (begin := some ⟨0, by decide⟩)) 300

end Tests.LiveServe
